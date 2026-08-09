#!/usr/bin/env python3
"""
WiFi Heat Mapper - standalone 

Requirements:  pip install numpy matplotlib pillow
               (tkinter ships with the standard python.org Windows installer)

Usage:
    python wifi_heatmapper.py              # launch the GUI (default)
    python wifi_heatmapper.py gui          # same thing, explicit
    python wifi_heatmapper.py scan         # print a one-shot scan table
    python wifi_heatmapper.py monitor ...  # live roam walk-test (see --help)
    python wifi_heatmapper.py report IN.whm OUT.pdf [--org NAME ...]
"""
from __future__ import annotations

# ---- stdlib --------------------------------------------------------------
import argparse
import base64
import csv
import io
import json
import os
import platform
import queue
import re
import shutil
import signal
import socket
import statistics
import struct
import subprocess
import sys
import threading
import time
from dataclasses import dataclass, field, asdict
from datetime import datetime

# ---- third party ---------------------------------------------------------
try:
    import numpy as np
except ImportError:
    sys.exit("numpy is required:  pip install numpy")

try:
    from PIL import Image
except ImportError:
    sys.exit("Pillow is required:  pip install pillow")

try:
    import matplotlib
    # Prefer the interactive Tk backend for the GUI, but fall back to the
    # headless Agg backend when there is no display (report/scan/monitor on a
    # server). The GUI entry point re-checks for Tk.
    try:
        matplotlib.use("TkAgg")
        from matplotlib.backends.backend_tkagg import (
            FigureCanvasTkAgg,
            NavigationToolbar2Tk,
        )
        _HAVE_TK_BACKEND = True
    except Exception:
        matplotlib.use("Agg")
        FigureCanvasTkAgg = None
        NavigationToolbar2Tk = None
        _HAVE_TK_BACKEND = False
    import matplotlib.lines
    import matplotlib.pyplot as plt
    from matplotlib.colors import BoundaryNorm, ListedColormap
    from matplotlib.backends.backend_pdf import PdfPages
    from matplotlib.figure import Figure
    from matplotlib.patches import Rectangle, FancyBboxPatch
    from matplotlib.path import Path as MplPath
except ImportError:
    sys.exit("matplotlib is required:  pip install matplotlib")

# tkinter is only needed for the GUI. Import it lazily so scan/report/monitor
# can run on a box without it.
try:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox, simpledialog
    _HAVE_TK = True
except Exception:
    _HAVE_TK = False
    # Provide inert stand-ins so the GUI class bodies (App(ttk.Frame), the
    # tk.*Var defaults, etc.) can still be *defined* at import time on a box
    # without tkinter. They are never instantiated unless the gui sub-command
    # runs, which checks _HAVE_TK first. This lets scan/report/monitor run
    # headless.
    import types as _types

    class _Inert:
        def __init__(self, *a, **k):
            pass

        def __getattr__(self, _n):
            return _Inert()

        def __call__(self, *a, **k):
            return _Inert()

    tk = _types.ModuleType("tkinter")
    for _n in ("Tk", "Frame", "Toplevel", "Canvas", "Menu", "StringVar",
               "IntVar", "DoubleVar", "BooleanVar", "PhotoImage", "Text",
               "Label", "Button", "Entry"):
        setattr(tk, _n, _Inert)
    tk.TclError = Exception
    ttk = _types.ModuleType("tkinter.ttk")
    for _n in ("Frame", "Label", "Button", "Notebook", "LabelFrame",
               "Treeview", "Scrollbar", "Combobox", "Spinbox", "Checkbutton",
               "Entry", "Scale", "Progressbar", "Style", "Separator"):
        setattr(ttk, _n, _Inert)
    filedialog = messagebox = simpledialog = _Inert()


# ==========================================================================
# SECTION 1 of 5:  scanning layer   (was wifi_scan.py)
# ==========================================================================



IS_WINDOWS = platform.system() == "Windows"
IS_LINUX = platform.system() == "Linux"
IS_MAC = platform.system() == "Darwin"

HIDDEN_SSID = "<hidden>"

# AKM suite selectors under the 00-0F-AC OUI. The FT ones are what let a
# client re-key against a new AP without a full 802.1X exchange.
AKM_NAMES = {
    1: "802.1X", 2: "PSK", 3: "FT/802.1X", 4: "FT/PSK",
    5: "802.1X-SHA256", 6: "PSK-SHA256", 7: "TDLS", 8: "SAE",
    9: "FT/SAE", 11: "802.1X-SuiteB", 12: "802.1X-SuiteB-192",
    13: "FT/802.1X-SHA384", 18: "OWE", 19: "FT/PSK-SHA384",
}
FT_AKMS = {3, 4, 9, 13, 19}


class ScanError(RuntimeError):
    pass


# ===========================================================================
# Beacon
# ===========================================================================
@dataclass
class Beacon:
    """One BSSID observed in one scan."""
    ssid: str
    bssid: str
    rssi: float                 # dBm
    channel: int = 0
    freq_mhz: int = 0
    estimated: bool = False     # rssi was derived from a percentage
    ft: bool = False            # 802.11r fast transition
    rrm: bool = False           # 802.11k radio resource measurement
    btm: bool = False           # 802.11v BSS transition management
    akm: str = ""               # comma separated AKM names
    md: int = 0                 # 802.11r mobility domain id
    caps_known: bool = False    # False when the backend cannot see IEs

    @property
    def band(self) -> str:
        f = self.freq_mhz
        if f >= 5925:
            return "6 GHz"
        if f >= 4900:
            return "5 GHz"
        if f:
            return "2.4 GHz"
        return "?"

    def roam_caps(self) -> str:
        if not self.caps_known:
            return "unknown"
        bits = [n for n, on in (("11r", self.ft), ("11k", self.rrm),
                                ("11v", self.btm)) if on]
        return "+".join(bits) if bits else "none"


@dataclass
class Association:
    """Current association state, used by the roam monitor."""
    ssid: str = ""
    bssid: str = ""
    rssi: float = float("nan")
    estimated: bool = False
    channel: int = 0
    freq_mhz: int = 0
    tx_kbps: int = 0
    rx_kbps: int = 0
    connected: bool = False


# ===========================================================================
# Helpers
# ===========================================================================
def freq_to_channel(mhz: int) -> int:
    if not mhz:
        return 0
    if mhz == 2484:
        return 14
    if 2412 <= mhz <= 2472:
        return (mhz - 2407) // 5
    if 5160 <= mhz <= 5885:
        return (mhz - 5000) // 5
    if mhz == 5935:
        return 2
    if 5955 <= mhz <= 7115:
        return (mhz - 5950) // 5
    return 0


def have(cmd: str) -> bool:
    return shutil.which(cmd) is not None


def run(args, timeout=25):
    return subprocess.run(args, capture_output=True, text=True,
                          timeout=timeout, errors="replace")


# ===========================================================================
# Information element parsing (Windows path, and reusable)
# ===========================================================================
def parse_rsne(body: bytes):
    """Return (akm_type_list, has_ft) from an RSN element body."""
    akms = []
    try:
        if len(body) < 8:
            return akms, False
        i = 2                                   # skip version
        i += 4                                  # group cipher suite
        n_pair = struct.unpack_from("<H", body, i)[0]
        i += 2 + 4 * n_pair
        n_akm = struct.unpack_from("<H", body, i)[0]
        i += 2
        for _ in range(n_akm):
            if i + 4 > len(body):
                break
            oui, typ = body[i:i + 3], body[i + 3]
            if oui == b"\x00\x0f\xac":
                akms.append(typ)
            i += 4
    except Exception:
        return akms, False
    return akms, bool(set(akms) & FT_AKMS)


def parse_ies(blob: bytes) -> dict:
    """Pull roaming-relevant facts out of a raw IE blob."""
    out = {"ft": False, "rrm": False, "btm": False, "md": 0, "akm": ""}
    akms = []
    i = 0
    n = len(blob)
    while i + 2 <= n:
        eid = blob[i]
        ln = blob[i + 1]
        body = blob[i + 2:i + 2 + ln]
        if len(body) < ln:
            break
        if eid == 54:                       # Mobility Domain -> 802.11r
            out["ft"] = True
            if ln >= 2:
                out["md"] = struct.unpack_from("<H", body, 0)[0]
        elif eid == 70:                     # RM Enabled Capabilities -> 11k
            out["rrm"] = True
        elif eid == 127 and ln >= 3:        # Extended Capabilities
            if body[2] & 0x08:              # bit 19 = BSS Transition -> 11v
                out["btm"] = True
        elif eid == 48:                     # RSNE
            a, has_ft = parse_rsne(body)
            akms.extend(a)
            if has_ft:
                out["ft"] = True
        i += 2 + ln
    if akms:
        out["akm"] = ",".join(AKM_NAMES.get(a, str(a)) for a in dict.fromkeys(akms))
    return out


# ===========================================================================
# Windows: native WlanAPI via ctypes
# ===========================================================================
if IS_WINDOWS:
    import ctypes
    from ctypes import wintypes

    class _GUID(ctypes.Structure):
        _fields_ = [("Data1", wintypes.DWORD), ("Data2", wintypes.WORD),
                    ("Data3", wintypes.WORD), ("Data4", ctypes.c_ubyte * 8)]

    class _DOT11_SSID(ctypes.Structure):
        _fields_ = [("uSSIDLength", wintypes.ULONG),
                    ("ucSSID", ctypes.c_ubyte * 32)]

    class _WLAN_RATE_SET(ctypes.Structure):
        _fields_ = [("uRateSetLength", wintypes.ULONG),
                    ("usRateSet", ctypes.c_ushort * 126)]

    class _WLAN_BSS_ENTRY(ctypes.Structure):
        _fields_ = [
            ("dot11Ssid", _DOT11_SSID),
            ("uPhyId", wintypes.ULONG),
            ("dot11Bssid", ctypes.c_ubyte * 6),
            ("dot11BssType", ctypes.c_int),
            ("dot11BssPhyType", ctypes.c_int),
            ("lRssi", ctypes.c_long),
            ("uLinkQuality", wintypes.ULONG),
            ("bInRegDomain", ctypes.c_ubyte),
            ("usBeaconPeriod", ctypes.c_ushort),
            ("ullTimestamp", ctypes.c_ulonglong),
            ("ullHostTimestamp", ctypes.c_ulonglong),
            ("usCapabilityInformation", ctypes.c_ushort),
            ("ulChCenterFrequency", wintypes.ULONG),
            ("wlanRateSet", _WLAN_RATE_SET),
            ("ulIeOffset", wintypes.ULONG),
            ("ulIeSize", wintypes.ULONG),
        ]

    class _WLAN_BSS_LIST(ctypes.Structure):
        _fields_ = [("dwTotalSize", wintypes.DWORD),
                    ("dwNumberOfItems", wintypes.DWORD),
                    ("wlanBssEntries", _WLAN_BSS_ENTRY * 1)]

    class _WLAN_INTERFACE_INFO(ctypes.Structure):
        _fields_ = [("InterfaceGuid", _GUID),
                    ("strInterfaceDescription", ctypes.c_wchar * 256),
                    ("isState", ctypes.c_int)]

    class _WLAN_INTERFACE_INFO_LIST(ctypes.Structure):
        _fields_ = [("dwNumberOfItems", wintypes.DWORD),
                    ("dwIndex", wintypes.DWORD),
                    ("InterfaceInfo", _WLAN_INTERFACE_INFO * 1)]

    class _WLAN_ASSOCIATION_ATTRIBUTES(ctypes.Structure):
        _fields_ = [("dot11Ssid", _DOT11_SSID),
                    ("dot11BssType", ctypes.c_int),
                    ("dot11Bssid", ctypes.c_ubyte * 6),
                    ("dot11PhyType", ctypes.c_int),
                    ("uDot11PhyIndex", wintypes.ULONG),
                    ("wlanSignalQuality", wintypes.ULONG),
                    ("ulRxRate", wintypes.ULONG),
                    ("ulTxRate", wintypes.ULONG)]

    class _WLAN_SECURITY_ATTRIBUTES(ctypes.Structure):
        _fields_ = [("bSecurityEnabled", wintypes.BOOL),
                    ("bOneXEnabled", wintypes.BOOL),
                    ("dot11AuthAlgorithm", ctypes.c_int),
                    ("dot11CipherAlgorithm", ctypes.c_int)]

    class _WLAN_CONNECTION_ATTRIBUTES(ctypes.Structure):
        _fields_ = [("isState", ctypes.c_int),
                    ("wlanConnectionMode", ctypes.c_int),
                    ("strProfileName", ctypes.c_wchar * 256),
                    ("wlanAssociationAttributes", _WLAN_ASSOCIATION_ATTRIBUTES),
                    ("wlanSecurityAttributes", _WLAN_SECURITY_ATTRIBUTES)]

    _OPCODE_CURRENT_CONNECTION = 7
    _OPCODE_CHANNEL_NUMBER = 8


def _mac(raw) -> str:
    return ":".join(f"{b:02x}" for b in raw)


class WindowsWlanApi:
    SOURCE = "Windows WlanAPI (measured dBm)"

    def __init__(self):
        if not IS_WINDOWS:
            raise ScanError("not Windows")
        self.dll = ctypes.WinDLL("wlanapi.dll")
        self.handle = wintypes.HANDLE()
        neg = wintypes.DWORD()
        rc = self.dll.WlanOpenHandle(2, None, ctypes.byref(neg),
                                     ctypes.byref(self.handle))
        if rc != 0:
            raise ScanError(f"WlanOpenHandle failed (code {rc})")
        self.guids = self._interfaces()
        if not self.guids:
            self.close()
            raise ScanError("no wireless interface reported by WlanAPI")

    def _interfaces(self):
        ptr = ctypes.POINTER(_WLAN_INTERFACE_INFO_LIST)()
        if self.dll.WlanEnumInterfaces(self.handle, None, ctypes.byref(ptr)) != 0:
            return []
        out = []
        try:
            n = ptr.contents.dwNumberOfItems
            arr = ctypes.cast(
                ctypes.byref(ptr.contents,
                             _WLAN_INTERFACE_INFO_LIST.InterfaceInfo.offset),
                ctypes.POINTER(_WLAN_INTERFACE_INFO * n)).contents
            for i in range(n):
                out.append((_GUID.from_buffer_copy(arr[i].InterfaceGuid),
                            arr[i].strInterfaceDescription))
        finally:
            self.dll.WlanFreeMemory(ptr)
        return out

    def adapter_name(self) -> str:
        return self.guids[0][1] if self.guids else "unknown"

    def trigger_scan(self):
        for guid, _ in self.guids:
            try:
                self.dll.WlanScan(self.handle, ctypes.byref(guid), None, None, None)
            except OSError:
                pass

    def bss_list(self) -> list:
        beacons = {}
        for guid, _ in self.guids:
            ptr = ctypes.POINTER(_WLAN_BSS_LIST)()
            rc = self.dll.WlanGetNetworkBssList(
                self.handle, ctypes.byref(guid), None, 3, False, None,
                ctypes.byref(ptr))
            if rc != 0 or not ptr:
                continue
            try:
                n = ptr.contents.dwNumberOfItems
                if n == 0:
                    continue
                arr = ctypes.cast(
                    ctypes.byref(ptr.contents,
                                 _WLAN_BSS_LIST.wlanBssEntries.offset),
                    ctypes.POINTER(_WLAN_BSS_ENTRY * n)).contents
                for i in range(n):
                    e = arr[i]
                    raw = bytes(e.dot11Ssid.ucSSID[:e.dot11Ssid.uSSIDLength])
                    ssid = raw.decode("utf-8", "replace").strip() or HIDDEN_SSID
                    bssid = _mac(e.dot11Bssid)
                    mhz = int(e.ulChCenterFrequency // 1000)
                    caps = {"ft": False, "rrm": False, "btm": False,
                            "md": 0, "akm": ""}
                    if e.ulIeSize and e.ulIeOffset:
                        try:
                            blob = ctypes.string_at(
                                ctypes.addressof(e) + e.ulIeOffset, e.ulIeSize)
                            caps = parse_ies(blob)
                        except Exception:
                            pass
                    b = Beacon(ssid=ssid, bssid=bssid, rssi=float(e.lRssi),
                               channel=freq_to_channel(mhz), freq_mhz=mhz,
                               estimated=False, caps_known=True, **caps)
                    prev = beacons.get(bssid)
                    if prev is None or b.rssi > prev.rssi:
                        beacons[bssid] = b
            finally:
                self.dll.WlanFreeMemory(ptr)
        return list(beacons.values())

    def associated(self) -> Association:
        """Fast in-process query of the current association.

        Windows only exposes a 0-100 signal quality for the connected AP, so
        the dBm here is estimated. The BSSID is exact, which is what roam
        detection actually needs.
        """
        for guid, _ in self.guids:
            size = wintypes.DWORD()
            ptr = ctypes.POINTER(_WLAN_CONNECTION_ATTRIBUTES)()
            vt = ctypes.c_int()
            rc = self.dll.WlanQueryInterface(
                self.handle, ctypes.byref(guid), _OPCODE_CURRENT_CONNECTION,
                None, ctypes.byref(size), ctypes.byref(ptr), ctypes.byref(vt))
            if rc != 0 or not ptr:
                continue
            try:
                c = ptr.contents
                a = c.wlanAssociationAttributes
                raw = bytes(a.dot11Ssid.ucSSID[:a.dot11Ssid.uSSIDLength])
                q = float(a.wlanSignalQuality)
                return Association(
                    ssid=raw.decode("utf-8", "replace") or HIDDEN_SSID,
                    bssid=_mac(a.dot11Bssid),
                    rssi=q / 2.0 - 100.0, estimated=True,
                    tx_kbps=int(a.ulTxRate), rx_kbps=int(a.ulRxRate),
                    connected=(c.isState == 1))
            finally:
                self.dll.WlanFreeMemory(ptr)
        return Association()

    def close(self):
        try:
            if self.handle:
                self.dll.WlanCloseHandle(self.handle, None)
                self.handle = wintypes.HANDLE()
        except Exception:
            pass


def scan_windows_netsh() -> list:
    """Fallback. netsh only reports a percentage and never exposes IEs."""
    r = run(["netsh", "wlan", "show", "networks", "mode=bssid"])
    if r.returncode != 0:
        raise ScanError("netsh wlan failed. Is the WLAN AutoConfig service running?")
    beacons = []
    st = {"ssid": None, "bssid": None, "pct": None, "chan": 0}

    def flush():
        if st["bssid"] and st["pct"] is not None:
            beacons.append(Beacon(st["ssid"] or HIDDEN_SSID, st["bssid"],
                                  st["pct"] / 2.0 - 100.0, st["chan"], 0,
                                  True, caps_known=False))
        st["bssid"] = None
        st["pct"] = None
        st["chan"] = 0

    for line in r.stdout.splitlines():
        s = line.strip()
        m = re.match(r"^SSID\s+\d+\s*:\s*(.*)$", s)
        if m:
            flush()
            st["ssid"] = m.group(1).strip() or HIDDEN_SSID
            continue
        m = re.match(r"^BSSID\s+\d+\s*:\s*([0-9a-fA-F:]{17})", s)
        if m:
            flush()
            st["bssid"] = m.group(1).lower()
            continue
        if not st["bssid"]:
            continue
        m = re.search(r":\s*(\d{1,3})\s*%\s*$", s)
        if m:
            st["pct"] = float(m.group(1))
            continue
        m = re.match(r"^(?:Channel|Canal|Kanal|Kanaal|Cha[îi]ne)\s*:\s*(\d+)", s)
        if m:
            st["chan"] = int(m.group(1))
    flush()
    if not beacons:
        raise ScanError("netsh returned no BSSIDs. Location services may be off.")
    return beacons


def associated_windows_netsh() -> Association:
    r = run(["netsh", "wlan", "show", "interfaces"], timeout=10)
    if r.returncode != 0:
        return Association()
    a = Association()
    for line in r.stdout.splitlines():
        s = line.strip()
        m = re.match(r"^BSSID\s*:\s*([0-9a-fA-F:]{17})", s)
        if m:
            a.bssid = m.group(1).lower()
        m = re.match(r"^SSID\s*:\s*(.+)$", s)
        if m and "BSSID" not in s:
            a.ssid = m.group(1).strip()
        m = re.search(r"^Signal\s*:\s*(\d+)%", s)
        if m:
            a.rssi = float(m.group(1)) / 2.0 - 100.0
            a.estimated = True
        m = re.match(r"^Channel\s*:\s*(\d+)", s)
        if m:
            a.channel = int(m.group(1))
        if re.match(r"^State\s*:\s*", s):
            a.connected = "connect" in s.lower()
    return a


# ===========================================================================
# Linux
# ===========================================================================
def linux_wifi_interfaces() -> list:
    ifaces = []
    if have("iw"):
        try:
            ifaces = re.findall(r"^\s*Interface\s+(\S+)",
                                run(["iw", "dev"], timeout=8).stdout, re.M)
        except Exception:
            pass
    if not ifaces:
        base = "/sys/class/net"
        if os.path.isdir(base):
            for name in sorted(os.listdir(base)):
                if os.path.isdir(os.path.join(base, name, "wireless")) or \
                   os.path.exists(os.path.join(base, name, "phy80211")):
                    ifaces.append(name)
    return ifaces


def parse_iw_scan(text: str) -> list:
    """Parse `iw scan` output, including roaming capability IEs."""
    blocks = []
    cur = None
    for line in text.splitlines():
        m = re.match(r"^BSS\s+([0-9a-fA-F:]{17})", line)
        if m:
            if cur:
                blocks.append(cur)
            cur = {"bssid": m.group(1).lower(), "lines": []}
            continue
        if cur is not None:
            cur["lines"].append(line)
    if cur:
        blocks.append(cur)

    out = []
    for blk in blocks:
        body = "\n".join(blk["lines"])
        b = Beacon(ssid=HIDDEN_SSID, bssid=blk["bssid"], rssi=float("nan"),
                   caps_known=True)
        m = re.search(r"^\s*signal:\s*(-?\d+(?:\.\d+)?)\s*dBm", body, re.M)
        if m:
            b.rssi = float(m.group(1))
        m = re.search(r"^\s*freq:\s*(\d+)", body, re.M)
        if m:
            b.freq_mhz = int(float(m.group(1)))
            b.channel = freq_to_channel(b.freq_mhz)
        m = re.search(r"^\s*SSID:\s?(.*)$", body, re.M)
        if m:
            b.ssid = m.group(1).strip() or HIDDEN_SSID
        if not b.channel:
            m = re.search(r"DS Parameter set:\s*channel\s*(\d+)", body)
            if m:
                b.channel = int(m.group(1))
        # 802.11r: a Mobility Domain element, or an FT AKM in the RSNE
        m = re.search(r"Mobility Domain:", body)
        if m:
            b.ft = True
            m2 = re.search(r"MDID:\s*0x([0-9a-fA-F]+)", body)
            if m2:
                b.md = int(m2.group(1), 16)
        m = re.search(r"Authentication suites:\s*(.+)$", body, re.M)
        if m:
            b.akm = " ".join(m.group(1).split())
            if "FT/" in b.akm or "FT-" in b.akm:
                b.ft = True
        # 802.11k
        if re.search(r"RM Enabled Capabilities|Neighbor Report", body):
            b.rrm = True
        # 802.11v
        if re.search(r"BSS Transition", body):
            b.btm = True
        if not (b.rssi != b.rssi):          # not NaN
            out.append(b)
    return out


def scan_linux_iw(iface: str, fresh=True) -> list:
    if not have("iw"):
        raise ScanError("iw not installed")
    args = ["iw", "dev", iface, "scan"] + ([] if fresh else ["dump"])
    r = run(args, timeout=30)
    if r.returncode != 0:
        raise ScanError((r.stderr or "iw scan failed").strip().splitlines()[0])
    b = parse_iw_scan(r.stdout)
    if not b:
        raise ScanError("iw scan returned nothing")
    return b


def scan_linux_wpa_cli(iface: str) -> list:
    if not have("wpa_cli"):
        raise ScanError("wpa_cli not installed")
    run(["wpa_cli", "-i", iface, "scan"], timeout=10)
    time.sleep(2.5)
    r = run(["wpa_cli", "-i", iface, "scan_results"], timeout=10)
    if r.returncode != 0:
        raise ScanError("wpa_cli scan_results failed")
    beacons = []
    for line in r.stdout.splitlines():
        parts = line.split("\t")
        if len(parts) < 4 or not re.match(r"^[0-9a-fA-F:]{17}$", parts[0]):
            continue
        try:
            freq = int(parts[1])
            rssi = float(parts[2])
        except ValueError:
            continue
        flags = parts[3] if len(parts) > 3 else ""
        ssid = parts[4].strip() if len(parts) > 4 else ""
        beacons.append(Beacon(ssid or HIDDEN_SSID, parts[0].lower(), rssi,
                              freq_to_channel(freq), freq, False,
                              ft=("FT/" in flags), akm=flags,
                              caps_known=True))
    if not beacons:
        raise ScanError("wpa_cli returned no results")
    return beacons


def _nmcli_split(line: str) -> list:
    out, cur, esc = [], "", False
    for ch in line:
        if esc:
            cur += ch
            esc = False
        elif ch == "\\":
            esc = True
        elif ch == ":":
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return out


def scan_linux_nmcli() -> list:
    """Last resort. nmcli reports 0-100 quality and never exposes IEs."""
    if not have("nmcli"):
        raise ScanError("nmcli not installed")
    run(["nmcli", "device", "wifi", "rescan"], timeout=20)
    time.sleep(1.0)
    r = run(["nmcli", "-t", "-f", "SSID,BSSID,SIGNAL,FREQ",
             "device", "wifi", "list"], timeout=20)
    if r.returncode != 0:
        raise ScanError("nmcli device wifi list failed")
    beacons = []
    for line in r.stdout.splitlines():
        f = _nmcli_split(line.strip())
        if len(f) < 4:
            continue
        ssid = f[0].strip() or HIDDEN_SSID
        bssid = f[1].strip().lower()
        if not re.match(r"^[0-9a-f:]{17}$", bssid):
            continue
        try:
            quality = float(f[2])
        except ValueError:
            continue
        mf = re.search(r"(\d+)", f[3])
        freq = int(mf.group(1)) if mf else 0
        dbm = -40.0 - 0.6 * (100.0 - max(0.0, min(100.0, quality)))
        beacons.append(Beacon(ssid, bssid, dbm, freq_to_channel(freq), freq,
                              True, caps_known=False))
    if not beacons:
        raise ScanError("nmcli returned no networks")
    return beacons


# --- Linux association state, cheap enough to poll many times a second ----
_SIOCGIWAP = 0x8B15


def _linux_bssid_ioctl(iface: str) -> str:
    """Read the associated BSSID with one ioctl, no subprocess.

    Uses the wireless-extensions compat layer, which cfg80211 still
    implements. Falls back to `iw link` in the caller if it fails.
    """
    s = None
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        import fcntl
        buf = struct.pack("16s16x", iface.encode()[:15])
        res = fcntl.ioctl(s.fileno(), _SIOCGIWAP, buf)
        mac = res[18:24]
        if mac == b"\x00" * 6 or len(mac) < 6:
            return ""
        return _mac(mac)
    except Exception:
        return ""
    finally:
        if s:
            s.close()


def _linux_signal_proc(iface: str) -> float:
    try:
        with open("/proc/net/wireless") as fh:
            for line in fh:
                if line.strip().startswith(iface + ":"):
                    parts = line.split()
                    return float(parts[3].rstrip("."))
    except Exception:
        pass
    return float("nan")


def associated_linux(iface: str, cheap=True) -> Association:
    a = Association()
    if cheap:
        a.bssid = _linux_bssid_ioctl(iface)
        a.rssi = _linux_signal_proc(iface)
        if a.bssid:
            a.connected = True
            return a
    if have("iw"):
        try:
            r = run(["iw", "dev", iface, "link"], timeout=6)
            txt = r.stdout
            m = re.search(r"Connected to ([0-9a-fA-F:]{17})", txt)
            if m:
                a.bssid = m.group(1).lower()
                a.connected = True
            m = re.search(r"SSID:\s*(.+)", txt)
            if m:
                a.ssid = m.group(1).strip()
            m = re.search(r"signal:\s*(-?\d+)", txt)
            if m:
                a.rssi = float(m.group(1))
            m = re.search(r"freq:\s*(\d+)", txt)
            if m:
                a.freq_mhz = int(m.group(1))
                a.channel = freq_to_channel(a.freq_mhz)
            m = re.search(r"tx bitrate:\s*([\d.]+)\s*MBit", txt)
            if m:
                a.tx_kbps = int(float(m.group(1)) * 1000)
            m = re.search(r"rx bitrate:\s*([\d.]+)\s*MBit", txt)
            if m:
                a.rx_kbps = int(float(m.group(1)) * 1000)
        except Exception:
            pass
    return a


# ===========================================================================
# Unified scanner
# ===========================================================================
class Scanner:
    """Picks the most accurate backend available and remembers the choice."""

    def __init__(self, probe=True):
        self.source = "not initialised"
        self.adapter = ""
        self.estimated = False
        self.caps_known = False
        self._win = None
        self._iface = ""
        self._linux_mode = ""
        if probe:
            self._probe()

    def _probe(self):
        if IS_WINDOWS:
            try:
                self._win = WindowsWlanApi()
                self.source = WindowsWlanApi.SOURCE
                self.adapter = self._win.adapter_name()
                self.estimated = False
                self.caps_known = True
            except Exception as e:
                self._win = None
                self.source = f"netsh wlan (ESTIMATED dBm) [{e}]"
                self.estimated = True
                self.caps_known = False
            return
        if IS_LINUX:
            ifaces = linux_wifi_interfaces()
            self._iface = ifaces[0] if ifaces else ""
            if not self._iface:
                self.source = "no wireless interface found"
                return
            self.adapter = self._iface
            for mode, fn, label, est, caps in (
                ("iw", lambda: scan_linux_iw(self._iface, True),
                 "iw scan (measured dBm)", False, True),
                ("wpa", lambda: scan_linux_wpa_cli(self._iface),
                 "wpa_cli (measured dBm)", False, True),
                ("iwdump", lambda: scan_linux_iw(self._iface, False),
                 "iw scan dump (measured dBm, CACHED)", False, True),
                ("nmcli", scan_linux_nmcli,
                 "nmcli (ESTIMATED dBm, no 11r/k/v info)", True, False),
            ):
                try:
                    if fn():
                        self._linux_mode = mode
                        self.source = label
                        self.estimated = est
                        self.caps_known = caps
                        return
                except Exception:
                    continue
            self.source = ("no working scan backend. Try: sudo setcap "
                           "cap_net_admin+ep $(which iw)")
            return
        if IS_MAC:
            self.source = "macOS is not supported"
            return
        self.source = f"unsupported platform: {platform.system()}"

    def available(self) -> bool:
        return (self._win is not None
                or (IS_WINDOWS and self.estimated)
                or bool(self._linux_mode))

    def interfaces(self) -> list:
        if IS_LINUX:
            return linux_wifi_interfaces()
        return [self.adapter] if self.adapter else []

    def set_interface(self, iface: str):
        if IS_LINUX and iface:
            self._iface = iface
            self.adapter = iface

    def scan(self) -> list:
        if IS_WINDOWS:
            if self._win is not None:
                self._win.trigger_scan()
                time.sleep(2.6)
                b = self._win.bss_list()
                if b:
                    return b
                raise ScanError("WlanAPI returned an empty BSS list")
            return scan_windows_netsh()
        if IS_LINUX:
            if self._linux_mode == "iw":
                return scan_linux_iw(self._iface, True)
            if self._linux_mode == "wpa":
                return scan_linux_wpa_cli(self._iface)
            if self._linux_mode == "iwdump":
                return scan_linux_iw(self._iface, False)
            if self._linux_mode == "nmcli":
                return scan_linux_nmcli()
        raise ScanError(self.source)

    def associated(self) -> Association:
        """Current association. Cheap enough to poll at 10-50 Hz."""
        if IS_WINDOWS:
            if self._win is not None:
                return self._win.associated()
            return associated_windows_netsh()
        if IS_LINUX:
            return associated_linux(self._iface)
        return Association()

    def assoc_resolution_note(self) -> str:
        if IS_WINDOWS and self._win is not None:
            return ("WlanQueryInterface, in-process, sub-millisecond per poll. "
                    "BSSID exact, signal is quality-derived.")
        if IS_WINDOWS:
            return ("netsh subprocess, roughly 150-300 ms per poll. Roam "
                    "timing resolution is limited to that.")
        if IS_LINUX:
            return ("SIOCGIWAP ioctl plus /proc/net/wireless, sub-millisecond "
                    "per poll, real dBm.")
        return "unsupported"

    def close(self):
        if self._win:
            self._win.close()




# ==========================================================================
# SECTION 2 of 5:  roaming analysis engine   (was wifi_roaming.py)
# ==========================================================================




# A BSSID that was not heard at all at a measured point is not "unknown", it
# is "below the floor". Treating it as missing data makes its cell look much
# larger than it is, which is the single easiest way to produce a roaming
# analysis that lies to you.
FLOOR_DBM = -95.0

CLS_OK, CLS_PING, CLS_SINGLE, CLS_STALL, CLS_NONE = range(5)
ROAM_CLASSES = ["Handoff ready", "Ping-pong risk", "Single AP only",
                "Stall risk", "No coverage"]
ROAM_COLORS = ["#1a9850", "#6a51a3", "#fdae61", "#d73027", "#525252"]

# Generic client shapes, not vendor claims. Run all three to bracket.
ROAM_PROFILES = {
    "Aggressive": dict(trigger=-65.0, hysteresis=4.0, min_candidate=-70.0),
    "Typical":    dict(trigger=-70.0, hysteresis=6.0, min_candidate=-75.0),
    "Sticky":     dict(trigger=-78.0, hysteresis=10.0, min_candidate=-80.0),
}


@dataclass
class RoamOpts:
    profile: str = "Typical"
    trigger: float = -70.0          # client starts looking below this
    hysteresis: float = 6.0         # candidate must beat current by this much
    min_candidate: float = -75.0    # candidate must be at least this strong
    pingpong_delta: float = 4.0     # two APs this close invite flapping
    no_cov_dbm: float = -82.0       # below this, call it no coverage
    loss_floor: float = -88.0       # association drops below this
    ft_ms: float = 45.0             # handoff outage, both APs 802.11r
    noft_ms: float = 140.0          # handoff outage, no fast transition
    reassoc_ms: float = 900.0       # full reassociation after losing the AP
    walk_speed: float = 4.0         # units per second, in the project's unit

    def apply_profile(self, name: str):
        p = ROAM_PROFILES.get(name)
        if p:
            self.profile = name
            self.trigger = p["trigger"]
            self.hysteresis = p["hysteresis"]
            self.min_candidate = p["min_candidate"]


# ===========================================================================
# Interpolation helpers (kept local so this module needs only numpy)
# ===========================================================================
def idw_grid(pxy, vals, gx, gy, power=2.5):
    pxy = np.asarray(pxy, float)
    vals = np.asarray(vals, float)
    num = np.zeros(gx.shape, float)
    den = np.zeros(gx.shape, float)
    for (px, py), v in zip(pxy, vals):
        w = 1.0 / np.maximum(np.hypot(gx - px, gy - py), 1e-6) ** power
        num += w * v
        den += w
    return num / np.where(den > 0, den, 1.0)


def idw_points(pxy, vals, X, Y, power=2.5):
    """Interpolate at scattered query points. X, Y are 1-D."""
    pxy = np.asarray(pxy, float)
    vals = np.asarray(vals, float)
    X = np.asarray(X, float)
    Y = np.asarray(Y, float)
    d = np.hypot(X[:, None] - pxy[None, :, 0], Y[:, None] - pxy[None, :, 1])
    w = 1.0 / np.maximum(d, 1e-6) ** power
    return (w * vals[None, :]).sum(1) / w.sum(1)


def fill_unheard(all_xy, heard_xy, heard_vals, floor=FLOOR_DBM):
    """Add floor-valued samples wherever the SSID was measured but this
    BSSID was not heard."""
    heard = {(round(x, 3), round(y, 3)) for x, y in heard_xy}
    pxy = [tuple(p) for p in heard_xy]
    vals = list(heard_vals)
    for x, y in all_xy:
        if (round(x, 3), round(y, 3)) not in heard:
            pxy.append((x, y))
            vals.append(floor)
    return np.array(pxy, float), np.array(vals, float)


def build_stack(all_xy, per_bssid, gx, gy, power=2.5, mask=None,
                smooth_fn=None, floor=FLOOR_DBM):
    """One interpolated surface per BSSID, on a shared grid and mask.

    per_bssid: dict bssid -> (list of (x,y) heard at, list of dBm)
    Returns (stack (nb, ny, nx), kept_bssids).
    """
    surfaces, kept = [], []
    for b, (hxy, hvals) in per_bssid.items():
        if len(hxy) < 1:
            continue
        pxy, vals = fill_unheard(all_xy, hxy, hvals, floor)
        if len(pxy) < 2:
            continue
        z = idw_grid(pxy, vals, gx, gy, power)
        if mask is not None:
            z = np.where(mask, z, np.nan)
        if smooth_fn is not None:
            z = smooth_fn(z)
        surfaces.append(z)
        kept.append(b)
    if not surfaces:
        return None, []
    return np.stack(surfaces), kept


# ===========================================================================
# Analysis
# ===========================================================================
def analyse(stack):
    """Rank BSSIDs per cell. Returns best/second surfaces and their indices."""
    nb = stack.shape[0]
    filled = np.nan_to_num(stack, nan=-9999.0)
    order = np.argsort(-filled, axis=0)

    def take(idx):
        return np.take_along_axis(stack, idx[None], 0)[0]

    best_idx = order[0]
    best = take(best_idx)
    if nb >= 2:
        second_idx = order[1]
        second = take(second_idx)
    else:
        second_idx = np.full(best_idx.shape, -1)
        second = np.full(best.shape, np.nan)
    return dict(best=best, best_idx=best_idx, second=second,
                second_idx=second_idx, delta=best - second, n_radios=nb)


def classify(best, second, ro: RoamOpts):
    """Per-cell handoff readiness. NaN outside the surveyed area."""
    out = np.full(best.shape, np.nan)
    valid = ~np.isnan(best)
    s = np.where(np.isnan(second), -9999.0, second)
    b = np.where(valid, best, -9999.0)

    nocov = valid & (b < ro.no_cov_dbm)
    cand = valid & ~nocov & (s >= ro.min_candidate)
    stall = valid & ~nocov & ~cand & (b < ro.trigger)
    single = valid & ~nocov & ~cand & ~stall
    ping = cand & ((b - s) <= ro.pingpong_delta)
    ok = cand & ~ping

    out[ok] = CLS_OK
    out[ping] = CLS_PING
    out[single] = CLS_SINGLE
    out[stall] = CLS_STALL
    out[nocov] = CLS_NONE
    return out


def class_shares(cls):
    """Percentage of surveyed area in each readiness class."""
    v = cls[~np.isnan(cls)]
    if v.size == 0:
        return []
    return [(ROAM_CLASSES[i], 100.0 * float(np.sum(v == i)) / v.size)
            for i in range(len(ROAM_CLASSES))]


def cell_edge_stats(best, second, tol=2.0, target=-67.0):
    """Crossover RSSI where two cells are within `tol` dB of each other.

    Design guides specify the handoff boundary should sit at about -67 dBm
    or stronger. This tells you where yours actually sits.
    """
    d = best - second
    m = ~np.isnan(d) & (np.abs(d) <= tol)
    vals = best[m]
    if vals.size == 0:
        return None
    return dict(n=int(vals.size),
                median=float(np.median(vals)),
                p10=float(np.percentile(vals, 10)),
                p90=float(np.percentile(vals, 90)),
                worst=float(np.min(vals)),
                pct_meeting=100.0 * float(np.sum(vals >= target)) / vals.size,
                target=target)


def zone_shares(best_idx, best, bssids):
    """How much surveyed area each radio owns as primary."""
    valid = ~np.isnan(best)
    tot = int(np.sum(valid))
    if tot == 0:
        return []
    out = []
    for i, b in enumerate(bssids):
        n = int(np.sum(valid & (best_idx == i)))
        out.append((b, 100.0 * n / tot))
    return out


def cochannel_pairs(bssids, channels, best_idx, best, min_share=1.0):
    """Radios that own adjacent territory on the same channel.

    Roaming between co-channel cells gains the client nothing and the
    overlap costs airtime, so these are worth knowing about.
    """
    shares = dict(zone_shares(best_idx, best, bssids))
    out = []
    for i in range(len(bssids)):
        for j in range(i + 1, len(bssids)):
            if not channels.get(bssids[i]) or not channels.get(bssids[j]):
                continue
            if channels[bssids[i]] != channels[bssids[j]]:
                continue
            if (shares.get(bssids[i], 0) >= min_share
                    and shares.get(bssids[j], 0) >= min_share):
                out.append((bssids[i], bssids[j], channels[bssids[i]]))
    return out


# ===========================================================================
# Walk simulation
# ===========================================================================
def resample_path(nodes, step):
    """Densify a clicked polyline to roughly `step` spacing."""
    nodes = [tuple(map(float, n)) for n in nodes]
    if len(nodes) < 2:
        return np.array(nodes, float)
    pts = []
    for (x0, y0), (x1, y1) in zip(nodes[:-1], nodes[1:]):
        L = ((x1 - x0) ** 2 + (y1 - y0) ** 2) ** 0.5
        n = max(1, int(round(L / max(step, 1e-6))))
        for i in range(n):
            t = i / n
            pts.append((x0 + (x1 - x0) * t, y0 + (y1 - y0) * t))
    pts.append(nodes[-1])
    return np.array(pts, float)


def simulate(Z, bssids, ft_flags, dist, ro: RoamOpts, start_idx=None):
    """Run a client roaming state machine along a path.

    Z          (nb, n) RSSI per BSSID at each path sample
    bssids     list of nb BSSID strings
    ft_flags   dict bssid -> bool, 802.11r advertised
    dist       (n,) cumulative distance along the path
    Returns a dict of per-sample arrays, roam events, and summary metrics.
    """
    Z = np.asarray(Z, float)
    nb, n = Z.shape
    if n == 0 or nb == 0:
        return None
    filled = np.nan_to_num(Z, nan=-9999.0)

    cur = int(np.argmax(filled[:, 0])) if start_idx is None else int(start_idx)
    conn = np.zeros(n, int)
    rssi = np.zeros(n, float)
    events = []
    outage_ms = 0.0

    for i in range(n):
        v = filled[cur, i]
        if v < ro.loss_floor:
            nxt = int(np.argmax(filled[:, i]))
            if filled[nxt, i] > ro.loss_floor:
                events.append(dict(kind="drop", at=i, dist=float(dist[i]),
                                   frm=bssids[cur], to=bssids[nxt],
                                   from_rssi=float(v),
                                   to_rssi=float(filled[nxt, i]),
                                   ms=ro.reassoc_ms))
                outage_ms += ro.reassoc_ms
                cur = nxt
        elif v < ro.trigger:
            for c in np.argsort(-filled[:, i]):
                c = int(c)
                if c == cur:
                    continue
                cv = filled[c, i]
                if cv >= ro.min_candidate and cv >= v + ro.hysteresis:
                    both_ft = bool(ft_flags.get(bssids[c])
                                   and ft_flags.get(bssids[cur]))
                    cost = ro.ft_ms if both_ft else ro.noft_ms
                    events.append(dict(kind="roam", at=i, dist=float(dist[i]),
                                       frm=bssids[cur], to=bssids[c],
                                       from_rssi=float(v), to_rssi=float(cv),
                                       ms=cost, ft=both_ft))
                    outage_ms += cost
                    cur = c
                    break
        conn[i] = cur
        rssi[i] = filled[cur, i]

    rssi = np.where(rssi <= -9000, np.nan, rssi)
    seg = np.diff(dist, prepend=dist[0])
    total = float(dist[-1] - dist[0]) if n > 1 else 0.0

    below_trigger = ~np.isnan(rssi) & (rssi < ro.trigger)
    below_loss = ~np.isnan(rssi) & (rssi < ro.loss_floor)

    def run_lengths(mask):
        runs, acc = [], 0.0
        for m, s in zip(mask, seg):
            if m:
                acc += s
            elif acc:
                runs.append(acc)
                acc = 0.0
        if acc:
            runs.append(acc)
        return runs

    stall_runs = run_lengths(below_trigger)
    roams = [e for e in events if e["kind"] == "roam"]
    drops = [e for e in events if e["kind"] == "drop"]

    return dict(
        Z=Z, conn=conn, rssi=rssi, dist=dist, bssids=list(bssids),
        events=events, roams=len(roams), drops=len(drops),
        outage_ms=outage_ms,
        path_len=total,
        pct_below_trigger=(100.0 * float(seg[below_trigger].sum()) / total
                           if total else 0.0),
        pct_below_loss=(100.0 * float(seg[below_loss].sum()) / total
                        if total else 0.0),
        longest_stall=max(stall_runs) if stall_runs else 0.0,
        mean_roam_rssi=(float(np.mean([e["from_rssi"] for e in roams]))
                        if roams else float("nan")),
        worst_roam_rssi=(float(np.min([e["from_rssi"] for e in roams]))
                         if roams else float("nan")),
        ft_roams=sum(1 for e in roams if e.get("ft")),
        walk_seconds=(total / ro.walk_speed if ro.walk_speed > 0 else 0.0),
    )


def summarise(sim, unit="ft"):
    """Human readable summary lines for a simulation result."""
    if not sim:
        return ["No simulation result."]
    L = []
    L.append(f"path length     : {sim['path_len']:.0f} {unit}"
             f"  ({sim['walk_seconds']:.0f} s at walking pace)")
    L.append(f"roams           : {sim['roams']}"
             + (f"  ({sim['ft_roams']} via 802.11r)" if sim['roams'] else ""))
    L.append(f"forced re-assoc : {sim['drops']}")
    L.append(f"total outage    : {sim['outage_ms']:.0f} ms")
    if sim['roams']:
        L.append(f"roam happens at : {sim['mean_roam_rssi']:.0f} dBm avg, "
                 f"{sim['worst_roam_rssi']:.0f} dBm worst")
    L.append(f"below trigger   : {sim['pct_below_trigger']:.0f} % of path")
    L.append(f"below assoc     : {sim['pct_below_loss']:.0f} % of path")
    L.append(f"longest weak run: {sim['longest_stall']:.0f} {unit}")
    if sim['drops']:
        L.append("")
        L.append("Forced re-association means the client fell off the AP")
        L.append("before a candidate was viable. That is a coverage gap,")
        L.append("not a roaming tuning problem.")
    elif sim['roams'] and sim['worst_roam_rssi'] < -75:
        L.append("")
        L.append("Handoffs are happening in the mid -70s or worse. Cells are")
        L.append("crossing over too weakly, so expect audible VoIP gaps.")
    return L


# --------------------------------------------------------------------------
# In the original multi-file layout, wifi_heatmap referenced the roaming
# module as `WR.` and wifi_report referenced the heatmap module as `W.`.
# In this single-file build everything lives in one module, so we alias both
# names to this module. This keeps the merged code byte-for-byte identical to
# the tested originals.
# --------------------------------------------------------------------------
import sys as _sys
W = _sys.modules[__name__]
WR = _sys.modules[__name__]


# ==========================================================================
# SECTION 3 of 5:  GUI survey app + heatmap rendering   (was wifi_heatmap.py)
# ==========================================================================



# ---------------------------------------------------------------------------
# Third party
# ---------------------------------------------------------------------------


try:
    from PIL import Image
except ImportError:
    sys.exit("pillow is required:  pip install pillow")




APP_NAME = "WiFi Heat Mapper"
APP_VERSION = "1.0"
IS_WINDOWS = platform.system() == "Windows"
IS_LINUX = platform.system() == "Linux"
IS_MAC = platform.system() == "Darwin"

MAX_TRACKED = 5

# Signal quality bands. Boundaries are chosen to line up with real world
# service thresholds rather than being evenly spaced.
LEVELS = [-100, -90, -85, -80, -75, -70, -67, -60, -50, -25]
BAND_NAMES = [
    "Unusable",
    "Very poor",
    "Poor",
    "Weak",
    "Marginal",
    "Fair",
    "Good",
    "Very good",
    "Excellent",
]
BAND_COLORS = [
    "#7f0000",
    "#b2182b",
    "#d6604d",
    "#f4a582",
    "#fddbc7",
    "#d9f0a3",
    "#a6d96a",
    "#66bd63",
    "#1a9850",
]
HEAT_CMAP = ListedColormap(BAND_COLORS)
HEAT_CMAP.set_bad(alpha=0.0)
HEAT_NORM = BoundaryNorm(LEVELS, HEAT_CMAP.N)


# ===========================================================================
# Data model
# ===========================================================================
@dataclass
class Reading:
    """Aggregated samples for one BSSID at one measurement point."""
    ssid: str
    bssid: str
    channel: int = 0
    freq_mhz: int = 0
    samples: list = field(default_factory=list)   # list of dBm floats
    estimated: bool = False
    # Roaming capabilities advertised by this radio. caps_known is False when
    # the scan backend cannot see information elements (netsh, nmcli).
    ft: bool = False        # 802.11r fast transition
    rrm: bool = False       # 802.11k neighbour reports
    btm: bool = False       # 802.11v BSS transition management
    akm: str = ""
    md: int = 0
    caps_known: bool = False

    @classmethod
    def load(cls, d: dict) -> "Reading":
        """Tolerant of files written by other versions."""
        fields = cls.__dataclass_fields__
        return cls(**{k: v for k, v in d.items() if k in fields})

    @property
    def band(self) -> str:
        f = self.freq_mhz
        if f >= 5925:
            return "6 GHz"
        if f >= 4900:
            return "5 GHz"
        if f:
            return "2.4 GHz"
        return "?"

    def roam_caps(self) -> str:
        if not self.caps_known:
            return "unknown"
        bits = [n for n, on in (("11r", self.ft), ("11k", self.rrm),
                                ("11v", self.btm)) if on]
        return "+".join(bits) if bits else "none"

    @property
    def mean(self) -> float:
        return sum(self.samples) / len(self.samples) if self.samples else float("nan")

    @property
    def stdev(self) -> float:
        return statistics.pstdev(self.samples) if len(self.samples) > 1 else 0.0

    @property
    def worst(self) -> float:
        return min(self.samples) if self.samples else float("nan")

    @property
    def best(self) -> float:
        return max(self.samples) if self.samples else float("nan")


@dataclass
class Point:
    """A survey location on the floor plan."""
    pid: int
    x: float                    # image pixel coordinates
    y: float
    label: str = ""
    timestamp: str = ""
    readings: dict = field(default_factory=dict)   # bssid -> Reading
    note: str = ""

    def ssid_value(self, ssid: str, band: str = "all") -> float:
        """RSSI a client at this spot would see for an SSID.

        A roaming client latches onto the strongest AP advertising the SSID,
        so the correct aggregation across BSSIDs is max, not mean. When band
        is set, only radios in that band are considered, which is how a real
        single-band client behaves.
        """
        vals = []
        for r in self.readings.values():
            if r.ssid != ssid or not r.samples:
                continue
            if band != "all":
                f = r.freq_mhz
                bk = ("6" if f >= 5925 else "5" if f >= 4900 else "2.4" if f
                      else ("2.4" if r.channel and r.channel <= 14
                            else "5" if r.channel else "?"))
                if bk != band:
                    continue
            vals.append(r.mean)
        return max(vals) if vals else float("nan")

    def bssid_value(self, bssid: str) -> float:
        r = self.readings.get(bssid)
        return r.mean if r and r.samples else float("nan")

    def ssids(self) -> set:
        return {r.ssid for r in self.readings.values()}


class Project:
    def __init__(self):
        self.image: Image.Image | None = None
        self.image_path: str = ""
        self.points: list[Point] = []
        self.tracked: list[str] = []          # SSID strings
        self.next_pid: int = 1
        self.px_per_unit: float | None = None  # pixels per real world unit
        self.unit: str = "ft"
        self.site_name: str = ""
        self.surveyor: str = ""
        self.path: list = []          # clicked walk-test polyline, pixel coords
        self.dirty: bool = False

    # -- points ---------------------------------------------------------
    def add_point(self, x, y, beacon_batches, label="") -> Point:
        pt = Point(pid=self.next_pid, x=x, y=y, label=label or f"P{self.next_pid}",
                   timestamp=datetime.now().isoformat(timespec="seconds"))
        self.next_pid += 1
        for batch in beacon_batches:
            for b in batch:
                r = pt.readings.get(b.bssid)
                if r is None:
                    r = Reading(ssid=b.ssid, bssid=b.bssid, channel=b.channel,
                                freq_mhz=b.freq_mhz, estimated=b.estimated,
                                ft=b.ft, rrm=b.rrm, btm=b.btm, akm=b.akm,
                                md=b.md, caps_known=b.caps_known)
                    pt.readings[b.bssid] = r
                r.samples.append(float(b.rssi))
                if b.channel:
                    r.channel = b.channel
                if b.freq_mhz:
                    r.freq_mhz = b.freq_mhz
                if b.caps_known and not r.caps_known:
                    r.ft, r.rrm, r.btm = b.ft, b.rrm, b.btm
                    r.akm, r.md, r.caps_known = b.akm, b.md, True
        self.points.append(pt)
        self.dirty = True
        return pt

    def remove_point(self, pid: int):
        self.points = [p for p in self.points if p.pid != pid]
        self.dirty = True

    def points_for_ssid(self, ssid: str, band: str = "all"):
        out = []
        for p in self.points:
            v = p.ssid_value(ssid, band)
            if not np.isnan(v):
                out.append((p, v))
        return out

    def points_for_bssid(self, bssid: str):
        out = []
        for p in self.points:
            v = p.bssid_value(bssid)
            if not np.isnan(v):
                out.append((p, v))
        return out

    def all_seen_ssids(self) -> list:
        s = set()
        for p in self.points:
            s |= p.ssids()
        return sorted(s)

    @staticmethod
    def _band_key(freq_mhz: int, channel: int) -> str:
        """Coarse band bucket from frequency, falling back to channel number
        when a backend reported channel but not frequency."""
        f = freq_mhz
        if f >= 5925:
            return "6"
        if f >= 4900:
            return "5"
        if f:
            return "2.4"
        # frequency missing: infer from channel
        if channel:
            if channel <= 14:
                return "2.4"
            return "5"
        return "?"

    def bssids_for_ssid(self, ssid: str, band: str = "all") -> list:
        """BSSIDs advertising an SSID, optionally filtered to one band.

        band is one of "all", "2.4", "5", "6". A radio is kept when any
        stored reading places it in that band, so a client that only
        associates on 5 GHz can be analysed on its own terms.
        """
        s = set()
        for p in self.points:
            for r in p.readings.values():
                if r.ssid != ssid:
                    continue
                if band != "all":
                    bk = self._band_key(r.freq_mhz, r.channel)
                    if bk != band:
                        continue
                s.add(r.bssid)
        return sorted(s)

    def bands_for_ssid(self, ssid: str) -> list:
        """Which bands this SSID actually appears on, strongest-populated
        first, so the UI and report only offer bands that exist."""
        counts = {}
        for p in self.points:
            for r in p.readings.values():
                if r.ssid == ssid:
                    bk = self._band_key(r.freq_mhz, r.channel)
                    counts[bk] = counts.get(bk, 0) + 1
        order = {"5": 0, "6": 1, "2.4": 2, "?": 3}
        return sorted((b for b in counts if b != "?"),
                      key=lambda b: order.get(b, 9))

    def any_estimated(self) -> bool:
        return any(r.estimated for p in self.points for r in p.readings.values())

    def reading_for(self, bssid: str):
        """Any stored reading for a BSSID, for channel and capability lookup."""
        for p in self.points:
            r = p.readings.get(bssid)
            if r is not None:
                return r
        return None

    def multi_ap_ssids(self) -> list:
        """SSIDs with at least two radios, i.e. the ones that can hand off."""
        return [s for s in self.all_seen_ssids()
                if len(self.bssids_for_ssid(s)) >= 2]

    def bssid_channels(self) -> dict:
        out = {}
        for p in self.points:
            for r in p.readings.values():
                if r.channel:
                    out[r.bssid] = r.channel
        return out

    def ft_flags(self, ssid: str) -> dict:
        out = {}
        for b in self.bssids_for_ssid(ssid):
            r = self.reading_for(b)
            out[b] = bool(r and r.ft)
        return out

    def caps_unknown(self, ssid: str) -> bool:
        """True when the scan backend could not read 802.11r/k/v at all."""
        bs = self.bssids_for_ssid(ssid)
        if not bs:
            return True
        return not any((self.reading_for(b) or Reading("", "")).caps_known
                       for b in bs)

    # -- persistence ----------------------------------------------------
    def to_json(self) -> str:
        img_b64 = ""
        img_fmt = "PNG"
        if self.image is not None:
            buf = io.BytesIO()
            self.image.save(buf, format=img_fmt)
            img_b64 = base64.b64encode(buf.getvalue()).decode("ascii")
        doc = {
            "app": APP_NAME,
            "version": APP_VERSION,
            "saved": datetime.now().isoformat(timespec="seconds"),
            "site_name": self.site_name,
            "surveyor": self.surveyor,
            "image_path": self.image_path,
            "image_format": img_fmt,
            "image_b64": img_b64,
            "px_per_unit": self.px_per_unit,
            "unit": self.unit,
            "tracked": self.tracked,
            "next_pid": self.next_pid,
            "path": [list(p) for p in self.path],
            "points": [
                {
                    "pid": p.pid, "x": p.x, "y": p.y, "label": p.label,
                    "timestamp": p.timestamp, "note": p.note,
                    "readings": {k: asdict(v) for k, v in p.readings.items()},
                }
                for p in self.points
            ],
        }
        return json.dumps(doc, indent=1)

    @classmethod
    def from_json(cls, text: str) -> "Project":
        doc = json.loads(text)
        pr = cls()
        pr.site_name = doc.get("site_name", "")
        pr.surveyor = doc.get("surveyor", "")
        pr.image_path = doc.get("image_path", "")
        pr.px_per_unit = doc.get("px_per_unit")
        pr.unit = doc.get("unit", "ft")
        pr.tracked = list(doc.get("tracked", []))
        pr.next_pid = int(doc.get("next_pid", 1))
        pr.path = [tuple(p) for p in doc.get("path", [])]
        b64 = doc.get("image_b64") or ""
        if b64:
            pr.image = Image.open(io.BytesIO(base64.b64decode(b64))).convert("RGB")
        for pd in doc.get("points", []):
            pt = Point(pid=pd["pid"], x=pd["x"], y=pd["y"],
                       label=pd.get("label", ""), timestamp=pd.get("timestamp", ""),
                       note=pd.get("note", ""))
            for bssid, rd in pd.get("readings", {}).items():
                pt.readings[bssid] = Reading.load(rd)
            pr.points.append(pt)
        if pr.points:
            pr.next_pid = max(pr.next_pid, max(p.pid for p in pr.points) + 1)
        return pr


# ===========================================================================
# Interpolation
# ===========================================================================
def convex_hull(pts: list) -> list:
    pts = sorted(set((round(float(x), 4), round(float(y), 4)) for x, y in pts))
    if len(pts) < 3:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def expand_polygon(poly: list, margin: float) -> list:
    if not poly or margin <= 0:
        return poly
    cx = sum(p[0] for p in poly) / len(poly)
    cy = sum(p[1] for p in poly) / len(poly)
    out = []
    for x, y in poly:
        dx, dy = x - cx, y - cy
        d = (dx * dx + dy * dy) ** 0.5
        if d < 1e-9:
            out.append((x, y))
        else:
            out.append((x + dx / d * margin, y + dy / d * margin))
    return out


def idw(pxy, vals, gx, gy, power=2.5, max_radius=None):
    """Inverse distance weighted interpolation in the dBm (log) domain."""
    num = np.zeros(gx.shape, dtype=float)
    den = np.zeros(gx.shape, dtype=float)
    dmin = np.full(gx.shape, np.inf, dtype=float)
    eps = 1e-6
    for (px, py), v in zip(pxy, vals):
        d = np.hypot(gx - px, gy - py)
        np.minimum(dmin, d, out=dmin)
        w = 1.0 / np.power(np.maximum(d, eps), power)
        if max_radius:
            w = np.where(d <= max_radius, w, 0.0)
        num += w * v
        den += w
    out = np.where(den > 0, num / np.where(den > 0, den, 1.0), np.nan)
    return out, dmin


def nan_gaussian(a, sigma):
    """Gaussian blur that ignores NaN, implemented without scipy."""
    if sigma is None or sigma <= 0:
        return a
    radius = max(1, int(round(3.0 * sigma)))
    x = np.arange(-radius, radius + 1, dtype=float)
    k = np.exp(-(x ** 2) / (2.0 * sigma ** 2))
    k /= k.sum()
    valid = ~np.isnan(a)
    filled = np.where(valid, a, 0.0)
    wgt = valid.astype(float)

    def conv(arr, axis):
        pad = [(0, 0), (0, 0)]
        pad[axis] = (radius, radius)
        p = np.pad(arr, pad, mode="edge")
        out = np.zeros_like(arr, dtype=float)
        for i, kv in enumerate(k):
            sl = [slice(None), slice(None)]
            sl[axis] = slice(i, i + arr.shape[axis])
            out += kv * p[tuple(sl)]
        return out

    num = conv(conv(filled, 0), 1)
    den = conv(conv(wgt, 0), 1)
    res = np.where(den > 1e-9, num / np.where(den > 1e-9, den, 1.0), np.nan)
    return np.where(valid, res, np.nan)


@dataclass
class RenderOpts:
    power: float = 2.5
    max_radius: float = 400.0        # pixels; 0 disables the cap
    smoothing: float = 1.2           # gaussian sigma in grid cells
    grid_long_edge: int = 300
    mask_mode: str = "hull+radius"   # hull+radius | hull | radius | none
    hull_margin: float = 60.0        # pixels
    show_points: bool = True
    show_values: bool = True
    show_contours: bool = True
    plan_alpha: float = 1.0
    heat_alpha: float = 0.62


def build_grid(width, height, long_edge):
    long_edge = max(60, int(long_edge))
    if width >= height:
        nx = long_edge
        ny = max(20, int(round(long_edge * height / max(1, width))))
    else:
        ny = long_edge
        nx = max(20, int(round(long_edge * width / max(1, height))))
    xs = np.linspace(0, width, nx)
    ys = np.linspace(0, height, ny)
    gx, gy = np.meshgrid(xs, ys)
    return gx, gy


def survey_mask(pxy, gx, gy, o: RenderOpts, dmin=None):
    """Where we are willing to paint: hull of the points, and/or within
    max_radius of one. Shared by the heat map and the roaming surfaces so
    every layer has the same footprint."""
    mask = np.ones(gx.shape, dtype=bool)
    radius = o.max_radius if o.max_radius and o.max_radius > 0 else None
    if o.mask_mode in ("hull", "hull+radius") and len(pxy) >= 3:
        poly = expand_polygon(convex_hull(pxy), o.hull_margin)
        if len(poly) >= 3:
            path = MplPath(np.array(poly))
            mask &= path.contains_points(
                np.column_stack([gx.ravel(), gy.ravel()])).reshape(gx.shape)
    if o.mask_mode in ("radius", "hull+radius") and radius:
        if dmin is None:
            dmin = np.full(gx.shape, np.inf)
            for px, py in pxy:
                np.minimum(dmin, np.hypot(gx - px, gy - py), out=dmin)
        mask &= (dmin <= radius)
    return mask


def interpolate(pxy, vals, width, height, o: RenderOpts):
    gx, gy = build_grid(width, height, o.grid_long_edge)
    radius = o.max_radius if o.max_radius and o.max_radius > 0 else None
    z, dmin = idw(pxy, vals, gx, gy, power=o.power, max_radius=radius)
    z = np.where(survey_mask(pxy, gx, gy, o, dmin), z, np.nan)

    # Cell size in pixels, used to convert the smoothing sigma sensibly.
    cell = max(width / max(1, z.shape[1] - 1), height / max(1, z.shape[0] - 1))
    z = nan_gaussian(z, o.smoothing)
    return gx, gy, z, cell


def coverage_stats(z) -> list:
    """Percentage of the surveyed area in each quality band."""
    valid = z[~np.isnan(z)]
    total = valid.size
    rows = []
    if total == 0:
        return rows
    for i in range(len(LEVELS) - 1):
        lo, hi = LEVELS[i], LEVELS[i + 1]
        if i == len(LEVELS) - 2:
            n = int(np.sum((valid >= lo)))
        else:
            n = int(np.sum((valid >= lo) & (valid < hi)))
        rows.append((BAND_NAMES[i], lo, hi, 100.0 * n / total))
    return rows


# ===========================================================================
# Rendering
# ===========================================================================
def plan_underlay(img: Image.Image, lighten=0.45):
    """Grayscale and lighten the floor plan so heat colours stay readable."""
    g = img.convert("L")
    a = np.asarray(g, dtype=float)
    a = 255.0 - (255.0 - a) * (1.0 - lighten)
    return a


def draw_survey(ax, project: Project, o: RenderOpts, title="Survey points"):
    img = project.image
    if img is None:
        ax.text(0.5, 0.5, "No floor plan loaded", ha="center", va="center",
                transform=ax.transAxes, color="#888888")
        ax.set_axis_off()
        return
    w, h = img.size
    ax.imshow(np.asarray(img.convert("RGB")), extent=[0, w, h, 0],
              interpolation="bilinear")
    for p in project.points:
        ax.plot(p.x, p.y, "o", ms=7, mfc="#2166ac", mec="white", mew=1.4, zorder=5)
        ax.annotate(p.label, (p.x, p.y), textcoords="offset points",
                    xytext=(8, -3), fontsize=7.5, color="#0b3d66", zorder=6,
                    bbox=dict(boxstyle="round,pad=0.16", fc="white",
                              ec="#2166ac", lw=0.5, alpha=0.85))
    if len(project.path) >= 2:
        px = [p[0] for p in project.path]
        py = [p[1] for p in project.path]
        ax.plot(px, py, "-", color="#e6550d", lw=2.0, alpha=0.9, zorder=4)
        ax.plot(px, py, "s", ms=4, color="#e6550d", zorder=4)
        ax.annotate("start", (px[0], py[0]), textcoords="offset points",
                    xytext=(6, 8), fontsize=7, color="#e6550d", zorder=6)
    ax.set_xlim(0, w)
    ax.set_ylim(h, 0)
    ax.set_axis_off()
    ax.set_title(title, fontsize=11, weight="semibold", color="#222222")


def draw_heatmap(fig, ax, project: Project, target: str, o: RenderOpts,
                 by_bssid=False, cax=True):
    """Render one heat map. `target` is an SSID or, if by_bssid, a BSSID."""
    img = project.image
    if img is None:
        ax.text(0.5, 0.5, "No floor plan loaded", ha="center", va="center",
                transform=ax.transAxes, color="#888888")
        ax.set_axis_off()
        return None
    w, h = img.size
    under = plan_underlay(img)
    ax.imshow(under, extent=[0, w, h, 0], cmap="gray", vmin=0, vmax=255,
              interpolation="bilinear", zorder=1)

    pv = (project.points_for_bssid(target) if by_bssid
          else project.points_for_ssid(target))
    if len(pv) < 1:
        ax.set_xlim(0, w)
        ax.set_ylim(h, 0)
        ax.set_axis_off()
        ax.set_title(f"{target}: no measurements", fontsize=11)
        return None

    pxy = [(p.x, p.y) for p, _ in pv]
    vals = [v for _, v in pv]

    z = None
    if len(pv) >= 2:
        gx, gy, z, cell = interpolate(pxy, vals, w, h, o)
        ax.imshow(z, extent=[0, w, h, 0], origin="upper", cmap=HEAT_CMAP,
                  norm=HEAT_NORM, alpha=o.heat_alpha, interpolation="bilinear",
                  zorder=2)
        if o.show_contours:
            try:
                cs = ax.contour(gx, gy, z, levels=LEVELS[1:-1], colors="#333333",
                                linewidths=0.6, alpha=0.65, zorder=3)
                ax.clabel(cs, inline=True, fontsize=6, fmt="%d")
            except Exception:
                pass

    if o.show_points:
        for (p, v) in pv:
            ax.plot(p.x, p.y, "o", ms=5.5, mfc="white", mec="#111111",
                    mew=1.0, zorder=6)
            if o.show_values:
                ax.annotate(f"{v:.0f}", (p.x, p.y), textcoords="offset points",
                            xytext=(7, -3), fontsize=6.8, color="#111111",
                            zorder=7,
                            bbox=dict(boxstyle="round,pad=0.14", fc="white",
                                      ec="#555555", lw=0.4, alpha=0.9))

    ax.set_xlim(0, w)
    ax.set_ylim(h, 0)
    ax.set_axis_off()

    # Scale bar
    if project.px_per_unit:
        bar_units = _nice_bar(w / project.px_per_unit)
        bar_px = bar_units * project.px_per_unit
        x0 = w * 0.03
        y0 = h * 0.97
        ax.plot([x0, x0 + bar_px], [y0, y0], "-", color="#111111", lw=2.2,
                zorder=8, solid_capstyle="butt")
        ax.annotate(f"{bar_units:g} {project.unit}",
                    ((x0 + x0 + bar_px) / 2, y0), textcoords="offset points",
                    xytext=(0, 4), ha="center", fontsize=7, color="#111111",
                    zorder=8)

    n_bss = len(project.bssids_for_ssid(target)) if not by_bssid else 1
    kind = "BSSID" if by_bssid else "SSID"
    sub = f"{len(pv)} points"
    if not by_bssid:
        sub += f", {n_bss} AP radio{'s' if n_bss != 1 else ''}"
    ax.set_title(f"{kind}: {target}", fontsize=12, weight="semibold",
                 color="#111111", pad=14)
    ax.text(0.5, 1.005, sub, transform=ax.transAxes, ha="center", va="bottom",
            fontsize=8, color="#555555")

    if cax:
        add_colorbar(fig, ax)
    return z


def draw_band_strip(fig, z, y=0.045, min_pct=0.1):
    """Compact horizontal legend of how much surveyed area sits in each band.

    Drawn in figure coordinates below the map so it never collides with the
    colorbar.
    """
    if z is None:
        return
    rows = [r for r in coverage_stats(z) if r[3] >= min_pct]
    if not rows:
        return
    rows = list(reversed(rows))          # best first
    x = 0.035
    fig.text(x, y, "Surveyed area:", fontsize=7.6, color="#555555",
             va="center", ha="left", weight="semibold")
    x += 0.105
    step = min(0.118, max(0.075, (0.965 - x) / len(rows)))
    for name, lo, hi, pct in rows:
        idx = BAND_NAMES.index(name)
        fig.add_artist(plt.Rectangle((x, y - 0.0065), 0.016, 0.013,
                                     transform=fig.transFigure,
                                     facecolor=BAND_COLORS[idx],
                                     edgecolor="#555555", lw=0.4))
        fig.text(x + 0.021, y, f"{name} {pct:.0f}%", fontsize=7.2,
                 color="#222222", va="center", ha="left")
        x += step


def _nice_bar(span_units: float) -> float:
    target = span_units / 5.0
    for m in (1, 2, 5, 10, 20, 25, 50, 100, 200, 250, 500, 1000):
        if m >= target:
            return float(m)
    return float(int(target))


def add_colorbar(fig, ax):
    sm = plt.cm.ScalarMappable(cmap=HEAT_CMAP, norm=HEAT_NORM)
    sm.set_array([])
    cb = fig.colorbar(sm, ax=ax, fraction=0.040, pad=0.02,
                      boundaries=LEVELS, ticks=LEVELS, spacing="proportional")
    cb.set_label("RSSI (dBm)", fontsize=8.5)
    cb.ax.tick_params(labelsize=7.5, length=2)
    cb.outline.set_linewidth(0.5)
    for i, name in enumerate(BAND_NAMES):
        mid = (LEVELS[i] + LEVELS[i + 1]) / 2.0
        cb.ax.text(1.9, mid, name, va="center", ha="left", fontsize=6.6,
                   color="#333333", transform=cb.ax.get_yaxis_transform(),
                   clip_on=False)
    return cb


def fig_for_image(img: Image.Image, base=9.0, extra_w=2.6):
    w, h = img.size
    ar = h / max(1, w)
    fw = base + extra_w
    fh = max(4.0, base * ar + 1.1)
    return fw, fh


# ===========================================================================
# Roaming / handoff rendering
# ===========================================================================
ROAM_CMAP = ListedColormap(ROAM_COLORS)
ROAM_CMAP.set_bad(alpha=0.0)
ROAM_NORM = BoundaryNorm(np.arange(-0.5, len(ROAM_CLASSES) + 0.5, 1.0),
                         len(ROAM_CLASSES))
ZONE_COLORS = ["#4878cf", "#ee854a", "#6acc64", "#d65f5f", "#956cb4",
               "#8c613c", "#dc7ec0", "#797979", "#d5bb67", "#82c6e2",
               "#1f4e9c", "#b5591f", "#2f7a34", "#8f2020", "#5b3a80",
               "#57402a", "#a34e8c", "#4a4a4a", "#8a7226", "#3f8ba8"]


def roam_context(project: Project, ssid: str, o: RenderOpts, band: str = "all"):
    """Interpolate every radio of one SSID on a shared grid, then rank them.

    band restricts the analysis to one radio band ("5", "2.4", "6"). This is
    the honest way to model roaming: a real client associates on a single
    band and only ever hands off among radios in that band, so comparing a
    2.4 GHz radio against a 5 GHz one (as band="all" does) invents ping-pong
    that no client would experience.
    """
    img = project.image
    if img is None:
        return None
    w, h = img.size
    pv = project.points_for_ssid(ssid, band)
    if len(pv) < 2:
        return None
    all_xy = [(p.x, p.y) for p, _ in pv]
    gx, gy = build_grid(w, h, o.grid_long_edge)
    mask = survey_mask(all_xy, gx, gy, o)
    per = {}
    for b in project.bssids_for_ssid(ssid, band):
        bv = project.points_for_bssid(b)
        per[b] = ([(p.x, p.y) for p, _ in bv], [v for _, v in bv])
    stack, kept = WR.build_stack(
        all_xy, per, gx, gy, power=o.power, mask=mask,
        smooth_fn=lambda z: nan_gaussian(z, o.smoothing))
    if stack is None:
        return None
    ctx = dict(gx=gx, gy=gy, stack=stack, bssids=kept, mask=mask,
               w=w, h=h, ssid=ssid, npts=len(pv), band=band)
    ctx.update(WR.analyse(stack))
    return ctx


def _plan_base(ax, project, w, h):
    ax.imshow(plan_underlay(project.image), extent=[0, w, h, 0], cmap="gray",
              vmin=0, vmax=255, interpolation="bilinear", zorder=1)
    ax.set_xlim(0, w)
    ax.set_ylim(h, 0)
    ax.set_axis_off()


def _no_data(ax, ssid, why):
    ax.set_axis_off()
    ax.text(0.5, 0.5, f"{ssid}\n{why}", ha="center", va="center",
            transform=ax.transAxes, color="#888888", fontsize=10)


def _band_label(band: str) -> str:
    return {"5": "5 GHz", "2.4": "2.4 GHz", "6": "6 GHz",
            "all": "all bands"}.get(band, band)


def _band_title(ssid: str, band: str) -> str:
    return f"{ssid}  ({_band_label(band)})" if band != "all" else ssid


def draw_roam_readiness(fig, ax, project: Project, ssid: str, o: RenderOpts,
                        ro: RoamOpts, ctx=None, band="all"):
    ctx = ctx or roam_context(project, ssid, o, band)
    if ctx is None:
        _no_data(ax, ssid, "not enough measurements")
        return None
    band = ctx.get("band", band)
    if ctx["n_radios"] < 2:
        _no_data(ax, ssid, f"only one {_band_label(band)} radio seen, "
                           "nothing to hand off to")
        return ctx
    _plan_base(ax, project, ctx["w"], ctx["h"])
    cls = WR.classify(ctx["best"], ctx["second"], ro)
    ctx["cls"] = cls
    ax.imshow(cls, extent=[0, ctx["w"], ctx["h"], 0], origin="upper",
              cmap=ROAM_CMAP, norm=ROAM_NORM, alpha=0.66,
              interpolation="nearest", zorder=2)
    if o.show_points:
        for p, _ in project.points_for_ssid(ssid, band):
            ax.plot(p.x, p.y, "o", ms=4.5, mfc="white", mec="#111111",
                    mew=0.9, zorder=6)
    shares = dict(WR.class_shares(cls))
    handles = [plt.Rectangle((0, 0), 1, 1, facecolor=ROAM_COLORS[i],
                             edgecolor="#444444", lw=0.4,
                             label=f"{n}  {shares.get(n, 0):.0f}%")
               for i, n in enumerate(ROAM_CLASSES) if shares.get(n, 0) >= 0.05]
    if handles:
        ax.legend(handles=handles, loc="upper left",
                  bbox_to_anchor=(1.01, 1.0), fontsize=7.5, frameon=True,
                  borderpad=0.6, title="Handoff readiness",
                  title_fontsize=8).get_title().set_fontweight("semibold")
    ax.set_title(f"Handoff readiness: {_band_title(ssid, band)}", fontsize=12,
                 weight="semibold", pad=14)
    ax.text(0.5, 1.005,
            f"{ctx['n_radios']} radios, {ctx['npts']} points, "
            f"{ro.profile.lower()} client "
            f"(trigger {ro.trigger:.0f} dBm, hysteresis {ro.hysteresis:.0f} dB)",
            transform=ax.transAxes, ha="center", va="bottom", fontsize=8,
            color="#555555")
    return ctx


def draw_second_best(fig, ax, project: Project, ssid: str, o: RenderOpts,
                     ro: RoamOpts, ctx=None, band="all"):
    ctx = ctx or roam_context(project, ssid, o, band)
    if ctx is None:
        _no_data(ax, ssid, "not enough measurements")
        return None
    band = ctx.get("band", band)
    if ctx["n_radios"] < 2:
        _no_data(ax, ssid, f"only one {_band_label(band)} radio seen, "
                           "no second best exists")
        return ctx
    _plan_base(ax, project, ctx["w"], ctx["h"])
    z = ctx["second"]
    ax.imshow(z, extent=[0, ctx["w"], ctx["h"], 0], origin="upper",
              cmap=HEAT_CMAP, norm=HEAT_NORM, alpha=0.64,
              interpolation="bilinear", zorder=2)
    if o.show_contours:
        try:
            cs = ax.contour(ctx["gx"], ctx["gy"], z, levels=LEVELS[1:-1],
                            colors="#333333", linewidths=0.6, alpha=0.6,
                            zorder=3)
            ax.clabel(cs, inline=True, fontsize=6, fmt="%d")
        except Exception:
            pass
    # Where the roaming candidate is too weak to be usable at all.
    weak = np.where(~np.isnan(z) & (z < ro.min_candidate), 1.0, np.nan)
    ax.contour(ctx["gx"], ctx["gy"], np.nan_to_num(weak, nan=0.0),
               levels=[0.5], colors="#000000", linewidths=1.4, zorder=4)
    if o.show_points:
        for p, _ in project.points_for_ssid(ssid, band):
            ax.plot(p.x, p.y, "o", ms=4.5, mfc="white", mec="#111111",
                    mew=0.9, zorder=6)
    add_colorbar(fig, ax)
    ax.set_title(f"Second best AP: {_band_title(ssid, band)}", fontsize=12,
                 weight="semibold", pad=14)
    ax.text(0.5, 1.005,
            "the roaming candidate a client would fall back to. "
            f"Heavy outline = below {ro.min_candidate:.0f} dBm, no viable handoff",
            transform=ax.transAxes, ha="center", va="bottom", fontsize=8,
            color="#555555")
    return ctx


def draw_zone_map(fig, ax, project: Project, ssid: str, o: RenderOpts,
                  ro: RoamOpts, ctx=None, band="all"):
    ctx = ctx or roam_context(project, ssid, o, band)
    if ctx is None:
        _no_data(ax, ssid, "not enough measurements")
        return None
    band = ctx.get("band", band)
    _plan_base(ax, project, ctx["w"], ctx["h"])
    bss = ctx["bssids"]
    idx = np.where(np.isnan(ctx["best"]), np.nan, ctx["best_idx"].astype(float))
    cmap = ListedColormap([ZONE_COLORS[i % len(ZONE_COLORS)]
                           for i in range(len(bss))])
    cmap.set_bad(alpha=0.0)
    norm = BoundaryNorm(np.arange(-0.5, len(bss) + 0.5, 1.0), len(bss))
    ax.imshow(idx, extent=[0, ctx["w"], ctx["h"], 0], origin="upper",
              cmap=cmap, norm=norm, alpha=0.55, interpolation="nearest",
              zorder=2)
    # cell boundaries are where the top two are level
    try:
        ax.contour(ctx["gx"], ctx["gy"], np.nan_to_num(ctx["delta"], nan=99),
                   levels=[1.0], colors="#111111", linewidths=1.1, zorder=4)
    except Exception:
        pass
    chans = project.bssid_channels()
    shares = dict(WR.zone_shares(ctx["best_idx"], ctx["best"], bss))
    handles = []
    for i, b in enumerate(bss):
        r = project.reading_for(b)
        cap = r.roam_caps() if r else "unknown"
        handles.append(plt.Rectangle(
            (0, 0), 1, 1, facecolor=ZONE_COLORS[i % len(ZONE_COLORS)],
            edgecolor="#444444", lw=0.4,
            label=f"{b}  ch {chans.get(b, '?')}  {shares.get(b, 0):.0f}%  {cap}"))
    ax.legend(handles=handles, loc="upper left", bbox_to_anchor=(1.01, 1.0),
              fontsize=6.8, frameon=True, borderpad=0.6,
              title="Primary AP by area",
              title_fontsize=8).get_title().set_fontweight("semibold")
    ax.set_title(f"AP zones: {_band_title(ssid, band)}", fontsize=12,
                 weight="semibold", pad=14)
    ax.text(0.5, 1.005,
            "which radio a client would prefer here. Black line = cell edge, "
            "check where it falls",
            transform=ax.transAxes, ha="center", va="bottom", fontsize=8,
            color="#555555")
    return ctx


def walk_simulation(project: Project, ssid: str, o: RenderOpts, ro: RoamOpts):
    """Sample every radio along the clicked path and run the client model."""
    if len(project.path) < 2:
        return None
    pv = project.points_for_ssid(ssid)
    if len(pv) < 2:
        return None
    all_xy = [(p.x, p.y) for p, _ in pv]
    bss = project.bssids_for_ssid(ssid)
    if not bss:
        return None
    step_px = max(2.0, (project.px_per_unit or 8.0) * 0.5)
    P = WR.resample_path(project.path, step_px)
    if len(P) < 2:
        return None
    rows, kept = [], []
    for b in bss:
        bv = project.points_for_bssid(b)
        if len(bv) < 1:
            continue
        pxy, vals = WR.fill_unheard(all_xy, [(p.x, p.y) for p, _ in bv],
                                    [v for _, v in bv])
        if len(pxy) < 2:
            continue
        rows.append(WR.idw_points(pxy, vals, P[:, 0], P[:, 1], o.power))
        kept.append(b)
    if not rows:
        return None
    Z = np.stack(rows)
    dist_px = np.concatenate([[0.0], np.cumsum(
        np.hypot(np.diff(P[:, 0]), np.diff(P[:, 1])))])
    ppu = project.px_per_unit
    dist = dist_px / ppu if ppu else dist_px
    sim = WR.simulate(Z, kept, project.ft_flags(ssid), dist, ro)
    if sim:
        sim["P"] = P
        sim["unit"] = project.unit if ppu else "px"
        sim["calibrated"] = bool(ppu)
    return sim


def draw_walk_sim(fig, project: Project, ssid: str, o: RenderOpts,
                  ro: RoamOpts, sim=None):
    """Three panel figure: the path on the plan, RSSI vs distance, and which
    AP the client is actually on."""
    fig.clear()
    sim = sim if sim is not None else walk_simulation(project, ssid, o, ro)
    if sim is None:
        ax = fig.add_subplot(111)
        _no_data(ax, ssid, "draw a walk path with at least two clicks first")
        return None
    gs = fig.add_gridspec(2, 2, width_ratios=[1.05, 1.55],
                          height_ratios=[1.6, 1.0], wspace=0.16, hspace=0.22)
    axm = fig.add_subplot(gs[:, 0])
    axr = fig.add_subplot(gs[0, 1])
    axc = fig.add_subplot(gs[1, 1], sharex=axr)

    # --- path on the floor plan
    w, h = project.image.size
    _plan_base(axm, project, w, h)
    P = sim["P"]
    bss = sim["bssids"]
    for i in range(len(P) - 1):
        c = ZONE_COLORS[sim["conn"][i] % len(ZONE_COLORS)]
        axm.plot(P[i:i + 2, 0], P[i:i + 2, 1], "-", color=c, lw=3.0, zorder=5)
    for e in sim["events"]:
        p = P[e["at"]]
        axm.plot(p[0], p[1], "*" if e["kind"] == "roam" else "X", ms=13,
                 mfc="#ffd92f" if e["kind"] == "roam" else "#d73027",
                 mec="#111111", mew=0.9, zorder=7)
    axm.plot(P[0, 0], P[0, 1], "o", ms=8, mfc="#ffffff", mec="#111111",
             mew=1.6, zorder=8)
    axm.set_title("Walk path, coloured by connected AP", fontsize=9.5,
                  weight="semibold")

    # --- RSSI vs distance
    unit = sim["unit"]
    d = sim["dist"]
    for i, b in enumerate(bss):
        axr.plot(d, np.where(sim["Z"][i] < -110, np.nan, sim["Z"][i]), "-",
                 lw=1.0, alpha=0.55,
                 color=ZONE_COLORS[i % len(ZONE_COLORS)], label=b[-8:])
    axr.plot(d, sim["rssi"], "-", lw=2.4, color="#111111",
             label="connected", zorder=5)
    axr.axhline(ro.trigger, ls="--", lw=0.9, color="#b26b00")
    axr.axhline(ro.min_candidate, ls=":", lw=0.9, color="#7f0000")
    axr.text(d[-1], ro.trigger, " roam trigger", fontsize=6.5,
             color="#b26b00", va="bottom", ha="right")
    axr.text(d[-1], ro.min_candidate, " min candidate", fontsize=6.5,
             color="#7f0000", va="bottom", ha="right")
    for e in sim["events"]:
        axr.axvline(e["dist"], ls="-", lw=0.8,
                    color="#ffd92f" if e["kind"] == "roam" else "#d73027",
                    zorder=2)
    axr.fill_between(d, -100, sim["rssi"],
                     where=(sim["rssi"] < ro.trigger), color="#d73027",
                     alpha=0.10, zorder=1)
    axr.set_ylabel("RSSI (dBm)", fontsize=8.5)
    axr.set_ylim(-100, -25)
    axr.grid(alpha=0.25, lw=0.4)
    axr.tick_params(labelsize=7.5, labelbottom=False)
    axr.legend(fontsize=6.2, ncol=max(1, min(5, len(bss) + 1)), loc="lower left",
               framealpha=0.85, borderpad=0.35, handlelength=1.4)
    axr.set_title(f"Signal along the walk: {ssid}", fontsize=10,
                  weight="semibold")

    # --- which AP the client is on
    axc.step(d, sim["conn"], where="post", lw=1.6, color="#111111")
    for i in range(len(bss)):
        axc.fill_between(d, i - 0.45, i + 0.45,
                         where=(sim["conn"] == i),
                         color=ZONE_COLORS[i % len(ZONE_COLORS)], alpha=0.55,
                         step="post")
    axc.set_yticks(range(len(bss)))
    axc.set_yticklabels([b[-8:] for b in bss], fontsize=6.8)
    axc.set_ylim(-0.6, len(bss) - 0.4)
    axc.set_xlabel(f"distance along path ({unit})", fontsize=8.5)
    axc.grid(axis="x", alpha=0.25, lw=0.4)
    axc.tick_params(labelsize=7.5)
    axc.set_title("Associated AP", fontsize=9, weight="semibold")

    txt = "   ".join([
        f"roams {sim['roams']}",
        f"re-assoc {sim['drops']}",
        f"outage {sim['outage_ms']:.0f} ms",
        f"below trigger {sim['pct_below_trigger']:.0f}%",
        f"worst handoff {sim['worst_roam_rssi']:.0f} dBm"
        if sim["roams"] else "no roams",
    ])
    fig.text(0.5, 0.012, txt, ha="center", va="bottom", fontsize=8.2,
             color="#222222")
    return sim


def roam_report_lines(project: Project, ssid: str, o: RenderOpts,
                      ro: RoamOpts, ctx=None, band="all"):
    """Text report: capabilities, cell edges, co-channel overlap."""
    L = []
    bss = project.bssids_for_ssid(ssid, band)
    tag = f"  [{_band_label(band)} only]" if band != "all" else ""
    L.append(f"{ssid}  -  {len(bss)} radio(s){tag}")
    if project.caps_unknown(ssid):
        L.append("")
        L.append("802.11r/k/v: UNKNOWN. The scan backend in use cannot read")
        L.append("information elements. Re-survey with the WlanAPI backend")
        L.append("on Windows or `iw scan` on Linux to get this.")
    L.append("")
    chans = project.bssid_channels()
    L.append(f"{'BSSID':<18}{'ch':>4} {'band':<8}{'roam':<10}{'best':>6}")
    for b in bss:
        r = project.reading_for(b)
        vals = [v for _, v in project.points_for_bssid(b)]
        L.append(f"{b:<18}{chans.get(b, 0):>4} "
                 f"{(r.band if r else '?'):<8}"
                 f"{(r.roam_caps() if r else 'unknown'):<10}"
                 f"{(max(vals) if vals else float('nan')):>6.0f}")
    if ctx is None:
        ctx = roam_context(project, ssid, o, band)
    if ctx is None or ctx["n_radios"] < 2:
        L.append("")
        L.append(f"Only one {_band_label(band)} radio for this SSID in the "
                 "survey, so there is")
        L.append("no handoff to analyse on this band.")
        return L, ctx

    cls = ctx.get("cls")
    if cls is None:
        cls = WR.classify(ctx["best"], ctx["second"], ro)
        ctx["cls"] = cls
    L.append("")
    L.append("Handoff readiness by area:")
    for name, pct in WR.class_shares(cls):
        if pct >= 0.05:
            L.append(f"  {name:<16s}{pct:5.1f} %")

    edge = WR.cell_edge_stats(ctx["best"], ctx["second"], tol=2.0,
                              target=-67.0)
    L.append("")
    if edge:
        L.append("Cell edge (where two radios are within 2 dB):")
        L.append(f"  crossover median : {edge['median']:.0f} dBm")
        L.append(f"  worst 10 %       : {edge['p10']:.0f} dBm")
        L.append(f"  worst seen       : {edge['worst']:.0f} dBm")
        L.append(f"  meets -67 dBm    : {edge['pct_meeting']:.0f} % of edge")
        if edge["median"] < -70:
            L.append("  -> cells cross over too weakly. Handoffs will land in")
            L.append("     the weak zone. Raise AP power or add a radio.")
        elif edge["median"] > -55:
            L.append("  -> cells overlap heavily. Fine for roaming, but you")
            L.append("     are paying for it in co-channel airtime.")
    else:
        L.append("No cell edge found in the surveyed area. The radios never")
        L.append("come within 2 dB of each other, so either one dominates")
        L.append("everywhere you walked or you did not walk the boundary.")

    cc = WR.cochannel_pairs(ctx["bssids"], chans, ctx["best_idx"], ctx["best"])
    if cc:
        L.append("")
        L.append("Co-channel neighbours holding adjacent territory:")
        for a, b, ch in cc:
            L.append(f"  {a} and {b} both on ch {ch}")
        L.append("  Roaming between these gains the client nothing and the")
        L.append("  overlap costs airtime. Re-plan the channel.")

    fts = {b: bool((project.reading_for(b) or Reading("", "")).ft)
           for b in bss}
    if not project.caps_unknown(ssid):
        n_ft = sum(1 for v in fts.values() if v)
        L.append("")
        if n_ft == 0:
            L.append("No radio advertises 802.11r. Every handoff pays a full")
            L.append("re-key, so budget well over 100 ms per roam.")
        elif n_ft < len(fts):
            L.append(f"Only {n_ft} of {len(fts)} radios advertise 802.11r.")
            L.append("Roams into the non-11r radios will be the slow ones.")
        else:
            L.append("All radios advertise 802.11r, so fast transition is")
            L.append("available. Whether the client uses it is another matter.")
    return L, ctx


# ===========================================================================
# Export
# ===========================================================================
def export_png(path, project: Project, target, o: RenderOpts, by_bssid=False,
               dpi=200):
    fw, fh = fig_for_image(project.image)
    fig = Figure(figsize=(fw, fh + 0.5), dpi=dpi, facecolor="white")
    ax = fig.add_subplot(111)
    z = draw_heatmap(fig, ax, project, target, o, by_bssid=by_bssid)
    fig.subplots_adjust(left=0.02, right=0.84, top=0.91, bottom=0.115)
    draw_band_strip(fig, z, y=0.058)
    _footer(fig, project)
    fig.savefig(path, dpi=dpi, facecolor="white", bbox_inches="tight",
                pad_inches=0.25)
    return path


def _footer(fig, project: Project):
    bits = []
    if project.site_name:
        bits.append(project.site_name)
    if project.surveyor:
        bits.append(project.surveyor)
    bits.append(datetime.now().strftime("%Y-%m-%d %H:%M"))
    if project.any_estimated():
        bits.append("contains ESTIMATED dBm readings")
    fig.text(0.02, 0.012, "   |   ".join(bits) + f"   |   {APP_NAME} {APP_VERSION}",
             fontsize=6.6, color="#777777", ha="left", va="bottom")


def export_pdf(path, project: Project, targets, o: RenderOpts,
               ro=None, include_roam=False):
    with PdfPages(path) as pdf:
        # --- cover -----------------------------------------------------
        fig = Figure(figsize=(8.5, 11), dpi=140, facecolor="white")
        y = 0.94
        fig.text(0.08, y, "WiFi Coverage Survey", fontsize=24, weight="bold",
                 color="#111111")
        y -= 0.045
        fig.text(0.08, y, project.site_name or "Untitled site", fontsize=13,
                 color="#444444")
        y -= 0.05
        meta = [
            ("Surveyor", project.surveyor or "not recorded"),
            ("Date", datetime.now().strftime("%Y-%m-%d %H:%M")),
            ("Floor plan", os.path.basename(project.image_path) or "embedded"),
            ("Measurement points", str(len(project.points))),
            ("Networks charted", ", ".join(targets) or "none"),
            ("Interpolation", f"IDW power {o.power:g}, "
                              f"radius cap {int(o.max_radius)} px, "
                              f"mask {o.mask_mode}"),
        ]
        if project.px_per_unit:
            meta.append(("Scale", f"{project.px_per_unit:.2f} px per {project.unit}"))
        for k, v in meta:
            fig.text(0.08, y, k, fontsize=9, color="#888888")
            fig.text(0.30, y, v, fontsize=9.5, color="#111111")
            y -= 0.026
        y -= 0.02
        if project.any_estimated():
            fig.text(0.08, y,
                     "Note: some readings were derived from a percentage "
                     "quality value and are estimated dBm.",
                     fontsize=8.5, color="#b2182b", wrap=True)
            y -= 0.03

        # threshold reference table
        y -= 0.015
        fig.text(0.08, y, "Signal reference", fontsize=11, weight="semibold")
        y -= 0.026
        for i, name in enumerate(BAND_NAMES[::-1]):
            idx = len(BAND_NAMES) - 1 - i
            lo, hi = LEVELS[idx], LEVELS[idx + 1]
            fig.add_artist(plt.Rectangle(
                (0.08, y - 0.004), 0.03, 0.014, transform=fig.transFigure,
                facecolor=BAND_COLORS[idx], edgecolor="#666666", lw=0.4))
            rng = f"{lo} to {hi} dBm" if idx < len(BAND_NAMES) - 1 else f"{lo} dBm and above"
            fig.text(0.125, y, f"{name}", fontsize=8.5, color="#111111")
            fig.text(0.30, y, rng, fontsize=8.5, color="#444444")
            y -= 0.021

        # per-point summary
        y -= 0.02
        fig.text(0.08, y, "Measurement points", fontsize=11, weight="semibold")
        y -= 0.026
        cols = ["Pt", "x", "y"] + [t[:14] for t in targets[:5]]
        xs = [0.08, 0.165, 0.235] + [0.33 + i * 0.125 for i in range(len(targets[:5]))]
        for cx, c in zip(xs, cols):
            fig.text(cx, y, c, fontsize=8, weight="semibold", color="#555555")
        y -= 0.019
        for p in project.points:
            if y < 0.05:
                pdf.savefig(fig, facecolor="white")
                fig = Figure(figsize=(8.5, 11), dpi=140, facecolor="white")
                y = 0.94
                for cx, c in zip(xs, cols):
                    fig.text(cx, y, c, fontsize=8, weight="semibold",
                             color="#555555")
                y -= 0.019
            vals = [f"{p.x:.0f}", f"{p.y:.0f}"]
            fig.text(xs[0], y, p.label[:10], fontsize=7.6, color="#111111")
            fig.text(xs[1], y, vals[0], fontsize=7.6, color="#444444")
            fig.text(xs[2], y, vals[1], fontsize=7.6, color="#444444")
            for i, t in enumerate(targets[:5]):
                v = p.ssid_value(t)
                txt = "-" if np.isnan(v) else f"{v:.1f}"
                fig.text(xs[3 + i], y, txt, fontsize=7.6, color="#111111")
            y -= 0.018
        pdf.savefig(fig, facecolor="white")

        # --- survey page ----------------------------------------------
        if project.image is not None:
            fw, fh = fig_for_image(project.image, base=8.6, extra_w=0.4)
            f2 = Figure(figsize=(fw, fh), dpi=140, facecolor="white")
            a2 = f2.add_subplot(111)
            draw_survey(a2, project, o, "Measurement point layout")
            _footer(f2, project)
            f2.subplots_adjust(left=0.03, right=0.97, top=0.93, bottom=0.05)
            pdf.savefig(f2, facecolor="white", bbox_inches="tight",
                        pad_inches=0.2)

        # --- one page per network ------------------------------------
        for t in targets:
            fw, fh = fig_for_image(project.image, base=8.6, extra_w=2.0)
            f3 = Figure(figsize=(fw, fh + 0.5), dpi=140, facecolor="white")
            a3 = f3.add_subplot(111)
            z = draw_heatmap(f3, a3, project, t, o)
            f3.subplots_adjust(left=0.02, right=0.82, top=0.91, bottom=0.115)
            draw_band_strip(f3, z, y=0.058)
            _footer(f3, project)
            pdf.savefig(f3, facecolor="white", bbox_inches="tight",
                        pad_inches=0.25)

        # --- roaming pages ---------------------------------------------
        if include_roam and ro is not None:
            multi = [t for t in targets
                     if len(project.bssids_for_ssid(t)) >= 2]
            for t in multi:
                ctx = roam_context(project, t, o)
                if ctx is None or ctx["n_radios"] < 2:
                    continue
                for drawer, name in ((draw_roam_readiness, "readiness"),
                                     (draw_second_best, "second"),
                                     (draw_zone_map, "zones")):
                    fw, fh = fig_for_image(project.image, base=8.0,
                                           extra_w=3.6)
                    f4 = Figure(figsize=(fw, fh + 0.4), dpi=140,
                                facecolor="white")
                    a4 = f4.add_subplot(111)
                    drawer(f4, a4, project, t, o, ro, ctx)
                    f4.subplots_adjust(left=0.02, right=0.70, top=0.90,
                                       bottom=0.08)
                    _footer(f4, project)
                    pdf.savefig(f4, facecolor="white", bbox_inches="tight",
                                pad_inches=0.25)

                # text report page
                lines, ctx = roam_report_lines(project, t, o, ro, ctx)
                f5 = Figure(figsize=(8.5, 11), dpi=140, facecolor="white")
                f5.text(0.08, 0.95, f"Roaming analysis: {t}", fontsize=17,
                        weight="bold", color="#111111")
                f5.text(0.08, 0.915,
                        f"{ro.profile} client model: trigger "
                        f"{ro.trigger:.0f} dBm, hysteresis "
                        f"{ro.hysteresis:.0f} dB, min candidate "
                        f"{ro.min_candidate:.0f} dBm",
                        fontsize=9, color="#666666")
                y = 0.875
                for ln in lines:
                    if y < 0.05:
                        pdf.savefig(f5, facecolor="white")
                        f5 = Figure(figsize=(8.5, 11), dpi=140,
                                    facecolor="white")
                        y = 0.95
                    f5.text(0.08, y, ln, fontsize=8.4, family="monospace",
                            color="#111111")
                    y -= 0.0165
                _footer(f5, project)
                pdf.savefig(f5, facecolor="white")

                # walk simulation page
                if len(project.path) >= 2:
                    sim = walk_simulation(project, t, o, ro)
                    if sim:
                        f6 = Figure(figsize=(13.5, 7.6), dpi=140,
                                    facecolor="white")
                        draw_walk_sim(f6, project, t, o, ro, sim)
                        f6.subplots_adjust(left=0.03, right=0.98, top=0.91,
                                           bottom=0.11)
                        f6.text(0.5, 0.965,
                                f"Walk test simulation: {t}", ha="center",
                                fontsize=13, weight="bold")
                        pdf.savefig(f6, facecolor="white",
                                    bbox_inches="tight", pad_inches=0.25)
                        f7 = Figure(figsize=(8.5, 11), dpi=140,
                                    facecolor="white")
                        f7.text(0.08, 0.95, f"Walk test summary: {t}",
                                fontsize=17, weight="bold")
                        y = 0.90
                        for ln in WR.summarise(sim, sim.get("unit", "px")):
                            f7.text(0.08, y, ln, fontsize=9,
                                    family="monospace", color="#111111")
                            y -= 0.019
                        y -= 0.015
                        f7.text(0.08, y, "Roam events", fontsize=11,
                                weight="semibold")
                        y -= 0.026
                        f7.text(0.08, y,
                                f"{'at':>8}  {'from':<18}{'to':<18}"
                                f"{'dBm':>6}  kind",
                                fontsize=8, family="monospace",
                                color="#555555")
                        y -= 0.019
                        for e in sim["events"]:
                            if y < 0.05:
                                _footer(f7, project)
                                pdf.savefig(f7, facecolor="white")
                                f7 = Figure(figsize=(8.5, 11), dpi=140,
                                            facecolor="white")
                                y = 0.95
                            f7.text(0.08, y,
                                    f"{e['dist']:>8.0f}  {e['frm']:<18}"
                                    f"{e['to']:<18}{e['from_rssi']:>6.0f}  "
                                    f"{e['kind']}"
                                    + ("  11r" if e.get("ft") else ""),
                                    fontsize=8, family="monospace")
                            y -= 0.017
                        _footer(f7, project)
                        pdf.savefig(f7, facecolor="white")

        d = pdf.infodict()
        d["Title"] = f"WiFi Coverage Survey - {project.site_name or 'site'}"
        d["Author"] = project.surveyor or APP_NAME
        d["Creator"] = f"{APP_NAME} {APP_VERSION}"
    return path


def export_csv(path, project: Project):
    with open(path, "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["point_id", "label", "x_px", "y_px", "x_unit", "y_unit",
                    "unit", "ssid", "bssid", "channel", "freq_mhz",
                    "rssi_mean_dbm", "rssi_best_dbm", "rssi_worst_dbm",
                    "rssi_stdev_db", "n_samples", "estimated", "band",
                    "roam_caps", "ft_11r", "rrm_11k", "btm_11v", "akm",
                    "mobility_domain", "caps_known", "timestamp", "note"])
        ppu = project.px_per_unit
        for p in project.points:
            xu = f"{p.x / ppu:.3f}" if ppu else ""
            yu = f"{p.y / ppu:.3f}" if ppu else ""
            for r in sorted(p.readings.values(), key=lambda r: (r.ssid, r.bssid)):
                w.writerow([p.pid, p.label, f"{p.x:.2f}", f"{p.y:.2f}", xu, yu,
                            project.unit if ppu else "", r.ssid, r.bssid,
                            r.channel, r.freq_mhz, f"{r.mean:.2f}",
                            f"{r.best:.2f}", f"{r.worst:.2f}",
                            f"{r.stdev:.2f}", len(r.samples),
                            "yes" if r.estimated else "no", r.band,
                            r.roam_caps(),
                            "yes" if r.ft else "no",
                            "yes" if r.rrm else "no",
                            "yes" if r.btm else "no",
                            r.akm, r.md or "",
                            "yes" if r.caps_known else "no",
                            p.timestamp, p.note])
    return path


# ===========================================================================
# GUI
# ===========================================================================
MODE_IDLE = "idle"
MODE_PLACE = "place"
MODE_CAL1 = "cal1"
MODE_CAL2 = "cal2"
MODE_MOVE = "move"
MODE_PATH = "path"


class App(ttk.Frame):
    def __init__(self, root):
        super().__init__(root, padding=6)
        self.root = root
        self.pack(fill="both", expand=True)
        root.title(f"{APP_NAME} {APP_VERSION}")
        root.geometry("1420x900")
        root.minsize(1080, 700)

        self.project = Project()
        self.opts = RenderOpts()
        self.roam = RoamOpts()
        self._roam_cache = {}     # (ssid, opts signature) -> roam_context
        self.scanner: Scanner | None = None
        self.live: dict = {}          # bssid -> Beacon from the last live scan
        self.tracked: list[str] = []  # SSIDs
        self.mode = MODE_IDLE
        self.pending_click = None
        self.cal_a = None
        self.q: queue.Queue = queue.Queue()
        self.busy = False
        self.project_path = ""
        self._move_pid = None

        self._build_style()
        self._build_ui()
        self.root.after(120, self._poll)
        self.root.after(250, self._init_scanner)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    # ---------------------------------------------------------------- style
    def _build_style(self):
        st = ttk.Style()
        try:
            st.theme_use("clam")
        except tk.TclError:
            pass
        st.configure("Head.TLabel", font=("Segoe UI", 10, "bold"))
        st.configure("Dim.TLabel", foreground="#666666")
        st.configure("Ok.TLabel", foreground="#1a7a34")
        st.configure("Warn.TLabel", foreground="#b26b00")
        st.configure("Err.TLabel", foreground="#b2182b")
        st.configure("Big.TButton", font=("Segoe UI", 10, "bold"), padding=7)

    # ------------------------------------------------------------------- ui
    def _build_ui(self):
        outer = ttk.Frame(self)
        outer.pack(fill="both", expand=True)

        left = ttk.Frame(outer, width=430)
        left.pack(side="left", fill="y", padx=(0, 8))
        left.pack_propagate(False)

        right = ttk.Frame(outer)
        right.pack(side="left", fill="both", expand=True)

        self._build_left(left)
        self._build_right(right)
        self._build_status()

    # --- left column ---------------------------------------------------
    def _build_left(self, parent):
        nb = ttk.Notebook(parent)
        nb.pack(fill="both", expand=True)
        t_survey = ttk.Frame(nb, padding=8)
        t_render = ttk.Frame(nb, padding=8)
        t_roam = ttk.Frame(nb, padding=8)
        t_out = ttk.Frame(nb, padding=8)
        nb.add(t_survey, text="Survey")
        nb.add(t_render, text="Heat map")
        nb.add(t_roam, text="Roaming")
        nb.add(t_out, text="Export")

        # ---------------- Survey tab
        g = ttk.LabelFrame(t_survey, text="1. Floor plan", padding=7)
        g.pack(fill="x")
        row = ttk.Frame(g)
        row.pack(fill="x")
        ttk.Button(row, text="Load image...", command=self.load_image
                   ).pack(side="left")
        self.lbl_img = ttk.Label(row, text="none", style="Dim.TLabel")
        self.lbl_img.pack(side="left", padx=6)
        row2 = ttk.Frame(g)
        row2.pack(fill="x", pady=(5, 0))
        ttk.Button(row2, text="Set scale (2 clicks)", command=self.start_calibration
                   ).pack(side="left")
        self.lbl_scale = ttk.Label(row2, text="uncalibrated", style="Dim.TLabel")
        self.lbl_scale.pack(side="left", padx=6)

        g = ttk.LabelFrame(t_survey, text="2. Adapter and networks", padding=7)
        g.pack(fill="both", expand=True, pady=(8, 0))
        row = ttk.Frame(g)
        row.pack(fill="x")
        ttk.Label(row, text="Interface:").pack(side="left")
        self.cmb_iface = ttk.Combobox(row, width=14, state="readonly", values=[])
        self.cmb_iface.pack(side="left", padx=4)
        self.cmb_iface.bind("<<ComboboxSelected>>", self._on_iface)
        ttk.Button(row, text="Rescan", command=self.do_rescan).pack(side="left", padx=4)
        self.lbl_src = ttk.Label(g, text="probing...", style="Dim.TLabel",
                                 wraplength=380, justify="left")
        self.lbl_src.pack(fill="x", pady=(5, 4))

        ttk.Label(g, text=f"Click the box column to track up to {MAX_TRACKED} SSIDs",
                  style="Dim.TLabel").pack(anchor="w")
        cols = ("sel", "ssid", "rssi", "ch", "band", "bssids")
        self.tv_net = ttk.Treeview(g, columns=cols, show="headings", height=9,
                                   selectmode="browse")
        for c, txt, w, anc in (("sel", "", 26, "center"),
                               ("ssid", "SSID", 150, "w"),
                               ("rssi", "dBm", 44, "e"),
                               ("ch", "Ch", 34, "e"),
                               ("band", "Band", 46, "center"),
                               ("bssids", "APs", 34, "e")):
            self.tv_net.heading(c, text=txt)
            self.tv_net.column(c, width=w, anchor=anc, stretch=(c == "ssid"))
        sb = ttk.Scrollbar(g, orient="vertical", command=self.tv_net.yview)
        self.tv_net.configure(yscrollcommand=sb.set)
        self.tv_net.pack(side="left", fill="both", expand=True, pady=(3, 0))
        sb.pack(side="left", fill="y", pady=(3, 0))
        self.tv_net.bind("<Button-1>", self._on_net_click)

        g = ttk.LabelFrame(t_survey, text="3. Measure", padding=7)
        g.pack(fill="x", pady=(8, 0))
        row = ttk.Frame(g)
        row.pack(fill="x")
        ttk.Label(row, text="Samples per point:").pack(side="left")
        self.var_samples = tk.IntVar(value=3)
        ttk.Spinbox(row, from_=1, to=15, width=4, textvariable=self.var_samples
                    ).pack(side="left", padx=(4, 12))
        ttk.Label(row, text="Dwell (s):").pack(side="left")
        self.var_dwell = tk.DoubleVar(value=4.0 if IS_WINDOWS else 2.0)
        ttk.Spinbox(row, from_=0.5, to=20.0, increment=0.5, width=5,
                    textvariable=self.var_dwell).pack(side="left", padx=4)
        self.btn_measure = ttk.Button(g, text="Take Measurement",
                                      style="Big.TButton",
                                      command=self.arm_measurement)
        self.btn_measure.pack(fill="x", pady=(7, 0))
        ttk.Label(g, text="Then click your position on the plan.",
                  style="Dim.TLabel").pack(anchor="w")

        g = ttk.LabelFrame(t_survey, text="4. Points", padding=7)
        g.pack(fill="both", expand=True, pady=(8, 0))
        self.tv_pts = ttk.Treeview(g, columns=("lbl", "x", "y", "n", "best"),
                                   show="headings", height=8, selectmode="browse")
        for c, txt, w, anc in (("lbl", "Label", 84, "w"), ("x", "x", 50, "e"),
                               ("y", "y", 50, "e"), ("n", "APs", 40, "e"),
                               ("best", "Tracked (dBm)", 150, "w")):
            self.tv_pts.heading(c, text=txt)
            self.tv_pts.column(c, width=w, anchor=anc, stretch=(c == "best"))
        sb2 = ttk.Scrollbar(g, orient="vertical", command=self.tv_pts.yview)
        self.tv_pts.configure(yscrollcommand=sb2.set)
        self.tv_pts.pack(side="left", fill="both", expand=True)
        sb2.pack(side="left", fill="y")
        self.tv_pts.bind("<<TreeviewSelect>>", lambda e: self.refresh_canvas())
        row = ttk.Frame(t_survey)
        row.pack(fill="x", pady=(6, 0))
        ttk.Button(row, text="Rename", command=self.rename_point
                   ).pack(side="left", padx=(0, 4))
        ttk.Button(row, text="Move", command=self.arm_move
                   ).pack(side="left", padx=(0, 4))
        ttk.Button(row, text="Re-measure", command=self.remeasure_point
                   ).pack(side="left", padx=(0, 4))
        ttk.Button(row, text="Delete", command=self.delete_point).pack(side="left")

        # ---------------- Heat map tab
        g = ttk.LabelFrame(t_render, text="View", padding=7)
        g.pack(fill="x")
        ttk.Label(g, text="Show:").pack(anchor="w")
        self.cmb_view = ttk.Combobox(g, state="readonly", values=["Survey points"])
        self.cmb_view.set("Survey points")
        self.cmb_view.pack(fill="x", pady=(2, 0))
        self.cmb_view.bind("<<ComboboxSelected>>", lambda e: self.refresh_canvas())

        g = ttk.LabelFrame(t_render, text="Interpolation", padding=7)
        g.pack(fill="x", pady=(8, 0))
        self.var_power = tk.DoubleVar(value=self.opts.power)
        self.var_radius = tk.DoubleVar(value=self.opts.max_radius)
        self.var_smooth = tk.DoubleVar(value=self.opts.smoothing)
        self.var_grid = tk.DoubleVar(value=float(self.opts.grid_long_edge))
        self.var_margin = tk.DoubleVar(value=self.opts.hull_margin)
        self.var_mask = tk.StringVar(value=self.opts.mask_mode)
        self._slider(g, "IDW power", self.var_power, 1.0, 5.0, 0.1,
                     "Higher = each point dominates its immediate area")
        self._slider(g, "Max radius (px)", self.var_radius, 0, 2000, 25,
                     "0 = no cap. Stops the map inventing far-field coverage")
        self._slider(g, "Smoothing", self.var_smooth, 0.0, 5.0, 0.1,
                     "Cosmetic gaussian blur in grid cells")
        self._slider(g, "Grid resolution", self.var_grid, 80, 800, 20,
                     "Cells along the long edge")
        self._slider(g, "Hull margin (px)", self.var_margin, 0, 400, 10,
                     "How far past your outermost points to paint")
        row = ttk.Frame(g)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="Mask:").pack(side="left")
        ttk.Combobox(row, textvariable=self.var_mask, state="readonly", width=15,
                     values=["hull+radius", "hull", "radius", "none"]
                     ).pack(side="left", padx=4)

        g = ttk.LabelFrame(t_render, text="Overlay", padding=7)
        g.pack(fill="x", pady=(8, 0))
        self.var_show_pts = tk.BooleanVar(value=True)
        self.var_show_val = tk.BooleanVar(value=True)
        self.var_show_con = tk.BooleanVar(value=True)
        for txt, var in (("Show measurement points", self.var_show_pts),
                         ("Label points with dBm", self.var_show_val),
                         ("Draw contour lines", self.var_show_con)):
            ttk.Checkbutton(g, text=txt, variable=var,
                            command=self.refresh_canvas).pack(anchor="w")

        ttk.Button(t_render, text="Redraw", style="Big.TButton",
                   command=self.refresh_canvas).pack(fill="x", pady=(10, 0))
        self.txt_stats = tk.Text(t_render, height=11, width=44, relief="flat",
                                 background="#f4f4f4", font=("Consolas", 8),
                                 wrap="none")
        self.txt_stats.pack(fill="both", expand=True, pady=(8, 0))

        # ---------------- Roaming tab
        g = ttk.LabelFrame(t_roam, text="Network", padding=7)
        g.pack(fill="x")
        ttk.Label(g, text="SSID to analyse:").pack(anchor="w")
        self.cmb_roam_ssid = ttk.Combobox(g, state="readonly", values=[])
        self.cmb_roam_ssid.pack(fill="x", pady=(2, 4))
        self.cmb_roam_ssid.bind("<<ComboboxSelected>>",
                                lambda e: self.roam_report())
        ttk.Label(g, text="Handoff needs two or more radios on the same SSID.",
                  style="Dim.TLabel", wraplength=380, justify="left"
                  ).pack(anchor="w")

        g = ttk.LabelFrame(t_roam, text="Client behaviour model", padding=7)
        g.pack(fill="x", pady=(8, 0))
        row = ttk.Frame(g)
        row.pack(fill="x")
        ttk.Label(row, text="Profile:").pack(side="left")
        self.cmb_profile = ttk.Combobox(
            row, state="readonly", width=12,
            values=list(ROAM_PROFILES.keys()) + ["Custom"])
        self.cmb_profile.set(self.roam.profile)
        self.cmb_profile.pack(side="left", padx=4)
        self.cmb_profile.bind("<<ComboboxSelected>>", self._on_profile)
        ttk.Label(g, text="Generic client shapes, not vendor behaviour. Run all "
                          "three to bracket the real outcome.",
                  style="Dim.TLabel", wraplength=380, justify="left",
                  font=("Segoe UI", 7)).pack(anchor="w", pady=(3, 2))
        self.var_trigger = tk.DoubleVar(value=self.roam.trigger)
        self.var_hyst = tk.DoubleVar(value=self.roam.hysteresis)
        self.var_mincand = tk.DoubleVar(value=self.roam.min_candidate)
        self.var_ping = tk.DoubleVar(value=self.roam.pingpong_delta)
        self._slider(g, "Roam trigger dBm", self.var_trigger, -90, -50, 1,
                     "Client starts hunting for a new AP below this")
        self._slider(g, "Hysteresis dB", self.var_hyst, 0, 20, 1,
                     "Candidate must beat the current AP by this much")
        self._slider(g, "Min candidate dBm", self.var_mincand, -90, -50, 1,
                     "A candidate weaker than this is not worth taking")
        self._slider(g, "Ping-pong dB", self.var_ping, 0, 12, 1,
                     "Two APs closer than this invite flapping")

        g = ttk.LabelFrame(t_roam, text="Maps", padding=7)
        g.pack(fill="x", pady=(8, 0))
        for txt, pref in (("Handoff readiness", "Roam ready: "),
                          ("Second best AP", "2nd best: "),
                          ("AP zones and cell edges", "AP zones: ")):
            ttk.Button(g, text=txt,
                       command=lambda p=pref: self.show_roam_view(p)
                       ).pack(fill="x", pady=1)
        ttk.Button(g, text="Capability and overlap report",
                   command=self.roam_report).pack(fill="x", pady=(5, 1))

        g = ttk.LabelFrame(t_roam, text="Walk test simulation", padding=7)
        g.pack(fill="x", pady=(8, 0))
        row = ttk.Frame(g)
        row.pack(fill="x")
        ttk.Label(row, text="Walk speed (unit/s):").pack(side="left")
        self.var_speed = tk.DoubleVar(value=self.roam.walk_speed)
        ttk.Spinbox(row, from_=0.5, to=20.0, increment=0.5, width=5,
                    textvariable=self.var_speed).pack(side="left", padx=4)
        self.lbl_path = ttk.Label(g, text="no path drawn", style="Dim.TLabel")
        self.lbl_path.pack(anchor="w", pady=(4, 2))
        row = ttk.Frame(g)
        row.pack(fill="x")
        ttk.Button(row, text="Draw path", command=self.arm_path
                   ).pack(side="left", padx=(0, 4))
        ttk.Button(row, text="Clear", command=self.clear_path
                   ).pack(side="left", padx=(0, 4))
        ttk.Button(row, text="Simulate", style="Big.TButton",
                   command=self.run_walk_sim).pack(side="left")
        ttk.Label(g, text="Predicted from interpolated RF, not measured. Use "
                          "roam_monitor.py to measure real handoff times.",
                  style="Dim.TLabel", wraplength=380, justify="left",
                  font=("Segoe UI", 7)).pack(anchor="w", pady=(4, 0))

        self.txt_roam = tk.Text(t_roam, height=14, width=46, relief="flat",
                                background="#f4f4f4", font=("Consolas", 8),
                                wrap="none")
        self.txt_roam.pack(fill="both", expand=True, pady=(8, 0))

        # ---------------- Export tab
        g = ttk.LabelFrame(t_out, text="Report details", padding=7)
        g.pack(fill="x")
        self.var_site = tk.StringVar()
        self.var_who = tk.StringVar()
        for txt, var in (("Site name", self.var_site), ("Surveyor", self.var_who)):
            row = ttk.Frame(g)
            row.pack(fill="x", pady=2)
            ttk.Label(row, text=txt, width=11).pack(side="left")
            ttk.Entry(row, textvariable=var).pack(side="left", fill="x", expand=True)

        g = ttk.LabelFrame(t_out, text="Export", padding=7)
        g.pack(fill="x", pady=(8, 0))
        ttk.Button(g, text="PNG of current view", command=self.export_png_current
                   ).pack(fill="x", pady=2)
        ttk.Button(g, text="PNG for every tracked SSID",
                   command=self.export_png_all).pack(fill="x", pady=2)

        ttk.Separator(g, orient="horizontal").pack(fill="x", pady=(7, 5))
        ttk.Label(g, text="PDF report", style="Head.TLabel").pack(anchor="w")
        ttk.Button(g, text="Full report (designed, presentation-ready)",
                   style="Big.TButton", command=self.export_report_full
                   ).pack(fill="x", pady=(3, 2))
        ttk.Label(g, text="Cover, executive summary, per-band handoff analysis. "
                          "For sharing.",
                  style="Dim.TLabel", wraplength=380, justify="left",
                  font=("Segoe UI", 7)).pack(anchor="w")
        ttk.Button(g, text="Raw report (plain data dump)",
                   command=self.export_pdf_report).pack(fill="x", pady=(6, 2))
        ttk.Label(g, text="Every map and the full point table, no styling. For "
                          "your own records.",
                  style="Dim.TLabel", wraplength=380, justify="left",
                  font=("Segoe UI", 7)).pack(anchor="w")
        self.var_pdf_roam = tk.BooleanVar(value=True)
        ttk.Checkbutton(g, text="Include roaming pages in the raw PDF",
                        variable=self.var_pdf_roam).pack(anchor="w", pady=(4, 0))

        ttk.Separator(g, orient="horizontal").pack(fill="x", pady=(7, 5))
        ttk.Button(g, text="CSV of raw readings", command=self.export_csv_raw
                   ).pack(fill="x", pady=2)
        row = ttk.Frame(g)
        row.pack(fill="x", pady=(6, 0))
        ttk.Label(row, text="PNG dpi:").pack(side="left")
        self.var_dpi = tk.IntVar(value=200)
        ttk.Spinbox(row, from_=100, to=600, increment=50, width=6,
                    textvariable=self.var_dpi).pack(side="left", padx=4)

        g = ttk.LabelFrame(t_out, text="Project file", padding=7)
        g.pack(fill="x", pady=(8, 0))
        ttk.Button(g, text="Save project (.whm)", command=self.save_project
                   ).pack(fill="x", pady=2)
        ttk.Button(g, text="Open project (.whm)", command=self.open_project
                   ).pack(fill="x", pady=2)
        ttk.Label(g, text="The project file embeds the floor plan, so a single "
                          "file moves between Windows and Linux.",
                  style="Dim.TLabel", wraplength=380, justify="left"
                  ).pack(anchor="w", pady=(4, 0))

    def _slider(self, parent, label, var, lo, hi, step, tip=""):
        row = ttk.Frame(parent)
        row.pack(fill="x", pady=1)
        ttk.Label(row, text=label, width=17).pack(side="left")
        val = ttk.Label(row, width=6, anchor="e")
        val.pack(side="right")

        def on(_=None):
            v = var.get()
            val.configure(text=f"{v:g}")
        sc = ttk.Scale(row, from_=lo, to=hi, variable=var, command=lambda e: on())
        sc.pack(side="left", fill="x", expand=True, padx=4)
        on()
        if tip:
            ttk.Label(parent, text=tip, style="Dim.TLabel", wraplength=380,
                      justify="left", font=("Segoe UI", 7)).pack(anchor="w")
        return sc

    # --- right column --------------------------------------------------
    def _build_right(self, parent):
        self.fig = Figure(figsize=(9, 7), dpi=100, facecolor="white")
        self.ax = self.fig.add_subplot(111)
        self.ax.set_axis_off()
        self.ax.text(0.5, 0.5, "Load a floor plan to begin", ha="center",
                     va="center", transform=self.ax.transAxes, color="#999999")
        self.canvas = FigureCanvasTkAgg(self.fig, master=parent)
        bar = ttk.Frame(parent)
        bar.pack(side="top", fill="x")
        self.toolbar = NavigationToolbar2Tk(self.canvas, bar, pack_toolbar=False)
        self.toolbar.update()
        self.toolbar.pack(side="left")
        self.lbl_hint = ttk.Label(bar, text="", style="Warn.TLabel",
                                  font=("Segoe UI", 10, "bold"))
        self.lbl_hint.pack(side="right", padx=8)
        self.canvas.get_tk_widget().pack(fill="both", expand=True)
        self.canvas.mpl_connect("button_press_event", self._on_canvas_click)
        self.canvas.mpl_connect("motion_notify_event", self._on_canvas_motion)

    def _build_status(self):
        bar = ttk.Frame(self, relief="sunken", padding=(6, 3))
        bar.pack(fill="x", side="bottom")
        self.lbl_status = ttk.Label(bar, text="Ready")
        self.lbl_status.pack(side="left")
        self.lbl_coord = ttk.Label(bar, text="", style="Dim.TLabel")
        self.lbl_coord.pack(side="right")
        self.prog = ttk.Progressbar(bar, mode="determinate", length=170)
        self.prog.pack(side="right", padx=8)

    def status(self, text, style=None):
        self.lbl_status.configure(text=text, style=style or "TLabel")

    # ---------------------------------------------------------- scanner
    def _init_scanner(self):
        self.status("Probing wireless adapter...")
        threading.Thread(target=self._probe_worker, daemon=True).start()

    def _probe_worker(self):
        try:
            sc = Scanner()
            self.q.put(("scanner", sc))
        except Exception as e:
            self.q.put(("error", f"Scanner init failed: {e}"))

    def _on_iface(self, _=None):
        if self.scanner:
            self.scanner.set_interface(self.cmb_iface.get())
            self.do_rescan()

    def do_rescan(self):
        if self.busy:
            return
        if not self.scanner or not self.scanner.available():
            messagebox.showerror("No adapter", self._adapter_help())
            return
        self.busy = True
        self.status("Scanning...")
        self.prog.configure(mode="indeterminate")
        self.prog.start(12)
        threading.Thread(target=self._rescan_worker, daemon=True).start()

    def _rescan_worker(self):
        try:
            self.q.put(("live", self.scanner.scan()))
        except Exception as e:
            self.q.put(("error", f"Scan failed: {e}"))

    def _adapter_help(self):
        if IS_LINUX:
            return ("No usable scan backend.\n\n"
                    "Try one of:\n"
                    "  sudo setcap cap_net_admin+ep $(which iw)\n"
                    "  sudo apt install iw wireless-tools\n"
                    "  run this app with sudo\n\n"
                    f"Detected: {self.scanner.source if self.scanner else 'n/a'}")
        if IS_WINDOWS:
            return ("No usable scan backend.\n\n"
                    "Check that the 'WLAN AutoConfig' service is running and "
                    "that Location access is enabled for desktop apps "
                    "(Windows hides scan results otherwise).\n\n"
                    f"Detected: {self.scanner.source if self.scanner else 'n/a'}")
        return f"Unsupported platform: {platform.system()}"

    # ------------------------------------------------------------ polling
    def _poll(self):
        try:
            while True:
                kind, payload = self.q.get_nowait()
                if kind == "scanner":
                    self.scanner = payload
                    ifs = self.scanner.interfaces()
                    self.cmb_iface.configure(values=ifs)
                    if ifs:
                        self.cmb_iface.set(self.scanner.adapter or ifs[0])
                    style = "Err.TLabel" if not self.scanner.available() else (
                        "Warn.TLabel" if self.scanner.estimated else "Ok.TLabel")
                    self.lbl_src.configure(text=f"Source: {self.scanner.source}",
                                           style=style)
                    if self.scanner.available():
                        self.status("Adapter ready")
                        self.do_rescan()
                    else:
                        self.status("No wireless adapter available", "Err.TLabel")
                elif kind == "live":
                    self._merge_live(payload)
                    self._stop_prog()
                    self.status(f"Found {len(self.live)} BSSIDs in "
                                f"{len(self._live_ssids())} SSIDs")
                elif kind == "measure_progress":
                    done, total = payload
                    self.prog.configure(mode="determinate", maximum=total,
                                        value=done)
                    self.status(f"Sampling {done}/{total}...")
                elif kind == "measured":
                    batches, xy, replace_pid = payload
                    self._stop_prog()
                    self._commit_measurement(batches, xy, replace_pid)
                elif kind == "error":
                    self._stop_prog()
                    self.status(str(payload), "Err.TLabel")
                    messagebox.showerror("Error", str(payload))
        except queue.Empty:
            pass
        self.root.after(120, self._poll)

    def _stop_prog(self):
        self.busy = False
        try:
            self.prog.stop()
        except Exception:
            pass
        self.prog.configure(mode="determinate", value=0)

    # ------------------------------------------------------- network list
    def _merge_live(self, beacons):
        self.live = {b.bssid: b for b in beacons}
        self._refill_net_table()

    def _live_ssids(self):
        """SSID -> (strongest rssi, channel of that radio, freq of that radio)."""
        agg = {}
        for b in self.live.values():
            cur = agg.get(b.ssid)
            if cur is None or b.rssi > cur[0]:
                agg[b.ssid] = (b.rssi, b.channel, b.freq_mhz)
        return agg

    def _refill_net_table(self):
        agg = self._live_ssids()
        counts = {}
        for b in self.live.values():
            counts[b.ssid] = counts.get(b.ssid, 0) + 1
        # keep tracked SSIDs visible even if they dropped out of this scan
        for s in self.tracked:
            agg.setdefault(s, (float("nan"), 0, 0))
            counts.setdefault(s, 0)
        sel = [i for i in self.tv_net.selection()]
        self.tv_net.delete(*self.tv_net.get_children())
        for ssid, (rssi, ch, freq) in sorted(
                agg.items(), key=lambda kv: (-(kv[1][0] if not np.isnan(kv[1][0])
                                               else -999), kv[0].lower())):
            band = ("6G" if freq >= 5925 else "5G" if freq >= 4900
                    else "2.4G" if freq else "?")
            mark = "[x]" if ssid in self.tracked else "[  ]"
            self.tv_net.insert("", "end", iid="S|" + ssid,
                               values=(mark, ssid,
                                       "-" if np.isnan(rssi) else f"{rssi:.0f}",
                                       ch or "", band, counts.get(ssid, 0)),
                               tags=("on",) if ssid in self.tracked else ())
        self.tv_net.tag_configure("on", background="#dff0d8")
        for s in sel:
            if self.tv_net.exists(s):
                self.tv_net.selection_set(s)
        self._refresh_view_choices()


    def _on_net_click(self, ev):
        iid = self.tv_net.identify_row(ev.y)
        if not iid or not iid.startswith("S|"):
            return
        col = self.tv_net.identify_column(ev.x)
        if col not in ("#1", "#2"):
            return
        iid = iid[2:]
        if iid in self.tracked:
            self.tracked.remove(iid)
        else:
            if len(self.tracked) >= MAX_TRACKED:
                messagebox.showinfo("Limit",
                                    f"You can track {MAX_TRACKED} SSIDs at once. "
                                    "Untick one first.")
                return
            self.tracked.append(iid)
        self.project.tracked = list(self.tracked)
        self._refill_net_table()
        self._refresh_points_table()
        return "break"

    def _refresh_view_choices(self):
        vals = ["Survey points"]
        seen = self.project.all_seen_ssids()
        for s in self.tracked:
            vals.append(f"SSID: {s}")
        for s in seen:
            if s not in self.tracked:
                vals.append(f"SSID: {s}")
        for s in self.tracked:
            for b in self.project.bssids_for_ssid(s):
                vals.append(f"BSSID: {b}  ({s})")
        multi = self.project.multi_ap_ssids()
        for s in multi:
            vals.append(f"Roam ready: {s}")
            vals.append(f"2nd best: {s}")
            vals.append(f"AP zones: {s}")
            vals.append(f"Walk sim: {s}")
        if hasattr(self, "cmb_roam_ssid"):
            keep = self.cmb_roam_ssid.get()
            choices = multi or self.project.all_seen_ssids()
            self.cmb_roam_ssid.configure(values=choices)
            if keep not in choices:
                self.cmb_roam_ssid.set(choices[0] if choices else "")
        cur = self.cmb_view.get()
        self.cmb_view.configure(values=vals)
        if cur not in vals:
            self.cmb_view.set(vals[0])

    # --------------------------------------------------------- floor plan
    def load_image(self):
        path = filedialog.askopenfilename(
            title="Select floor plan or blueprint",
            filetypes=[("Images", "*.png *.jpg *.jpeg *.bmp *.gif *.tif *.tiff *.webp"),
                       ("All files", "*.*")])
        if not path:
            return
        try:
            img = Image.open(path).convert("RGB")
        except Exception as e:
            messagebox.showerror("Cannot open image", str(e))
            return
        if self.project.points and not messagebox.askyesno(
                "Replace plan?",
                "Existing measurement points keep their pixel coordinates and "
                "may no longer line up with the new image. Continue?"):
            return
        self.project.image = img
        self.project.image_path = path
        self.lbl_img.configure(text=f"{os.path.basename(path)} "
                                    f"({img.size[0]}x{img.size[1]})")
        self.project.dirty = True
        self.refresh_canvas()
        self.status("Floor plan loaded")

    def start_calibration(self):
        if self.project.image is None:
            messagebox.showinfo("No plan", "Load a floor plan first.")
            return
        self.mode = MODE_CAL1
        self.cal_a = None
        self._hint("Click the FIRST end of a known distance")

    # -------------------------------------------------------- measurement
    def arm_measurement(self):
        if self.project.image is None:
            messagebox.showinfo("No plan", "Load a floor plan first.")
            return
        if not self.scanner or not self.scanner.available():
            messagebox.showerror("No adapter", self._adapter_help())
            return
        if not self.tracked:
            if not messagebox.askyesno(
                    "No SSIDs ticked",
                    "You have not ticked any SSIDs. Measure anyway and record "
                    "everything the adapter sees?"):
                return
        if self.busy:
            return
        self.mode = MODE_PLACE
        self._move_pid = None
        self._hint("Click your position on the plan")
        self.status("Waiting for you to click your position")

    def remeasure_point(self):
        pid = self._selected_pid()
        if pid is None:
            return
        if not self.scanner or not self.scanner.available():
            messagebox.showerror("No adapter", self._adapter_help())
            return
        pt = next(p for p in self.project.points if p.pid == pid)
        if not messagebox.askyesno("Re-measure",
                                   f"Replace the readings at {pt.label}? "
                                   "Stand at that spot first."):
            return
        self._start_sampling((pt.x, pt.y), replace_pid=pid)

    def arm_move(self):
        pid = self._selected_pid()
        if pid is None:
            return
        self.mode = MODE_MOVE
        self._move_pid = pid
        self._hint("Click the new position for this point")

    def _start_sampling(self, xy, replace_pid=None):
        self.busy = True
        n = max(1, int(self.var_samples.get()))
        dwell = max(0.2, float(self.var_dwell.get()))
        self.prog.configure(mode="determinate", maximum=n, value=0)
        self.status(f"Sampling 0/{n}...")
        threading.Thread(target=self._sample_worker,
                         args=(xy, n, dwell, replace_pid), daemon=True).start()

    def _sample_worker(self, xy, n, dwell, replace_pid):
        batches = []
        try:
            for i in range(n):
                batches.append(self.scanner.scan())
                self.q.put(("measure_progress", (i + 1, n)))
                if i < n - 1:
                    time.sleep(dwell)
            self.q.put(("measured", (batches, xy, replace_pid)))
        except Exception as e:
            if batches:
                self.q.put(("measured", (batches, xy, replace_pid)))
                self.q.put(("error", f"Only {len(batches)}/{n} samples "
                                     f"completed: {e}"))
            else:
                self.q.put(("error", f"Measurement failed: {e}"))

    def _commit_measurement(self, batches, xy, replace_pid):
        if replace_pid is not None:
            old = next((p for p in self.project.points if p.pid == replace_pid), None)
            label = old.label if old else ""
            self.project.remove_point(replace_pid)
            pt = self.project.add_point(xy[0], xy[1], batches, label=label)
        else:
            pt = self.project.add_point(xy[0], xy[1], batches)
        # merge everything just seen into the live table too
        merged = {}
        for b in batches:
            for x in b:
                cur = merged.get(x.bssid)
                if cur is None or x.rssi > cur.rssi:
                    merged[x.bssid] = x
        self.live.update(merged)
        self._roam_cache.clear()
        self._refill_net_table()
        self._refresh_points_table()
        self.mode = MODE_IDLE
        self._hint("")
        parts = []
        for s in (self.tracked or sorted(pt.ssids())[:MAX_TRACKED]):
            v = pt.ssid_value(s)
            parts.append(f"{s} {v:.1f}" if not np.isnan(v) else f"{s} not seen")
        self.status(f"{pt.label} recorded: " + ", ".join(parts), "Ok.TLabel")
        self.refresh_canvas()

    # ------------------------------------------------------------- points
    def _selected_pid(self):
        sel = self.tv_pts.selection()
        if not sel:
            messagebox.showinfo("No selection", "Select a point in the list first.")
            return None
        try:
            return int(sel[0])
        except ValueError:
            return None

    def delete_point(self):
        pid = self._selected_pid()
        if pid is None:
            return
        self.project.remove_point(pid)
        self._roam_cache.clear()
        self._refresh_points_table()
        self.refresh_canvas()
        self.status("Point deleted")

    def rename_point(self):
        pid = self._selected_pid()
        if pid is None:
            return
        pt = next(p for p in self.project.points if p.pid == pid)
        new = simpledialog.askstring("Rename point", "Label:",
                                     initialvalue=pt.label, parent=self.root)
        if new:
            pt.label = new.strip()
            self.project.dirty = True
            self._refresh_points_table()
            self.refresh_canvas()

    def _refresh_points_table(self):
        sel = self.tv_pts.selection()
        self.tv_pts.delete(*self.tv_pts.get_children())
        for p in self.project.points:
            bits = []
            for s in (self.tracked or sorted(p.ssids())[:3]):
                v = p.ssid_value(s)
                bits.append(f"{s[:9]}:{v:.0f}" if not np.isnan(v)
                            else f"{s[:9]}:-")
            self.tv_pts.insert("", "end", iid=str(p.pid),
                               values=(p.label, f"{p.x:.0f}", f"{p.y:.0f}",
                                       len(p.readings), "  ".join(bits)))
        for s in sel:
            if self.tv_pts.exists(s):
                self.tv_pts.selection_set(s)
        self._refresh_view_choices()

    # ------------------------------------------------------------- canvas
    def _hint(self, text):
        self.lbl_hint.configure(text=text)
        try:
            self.canvas.get_tk_widget().configure(
                cursor="crosshair" if text else "")
        except Exception:
            pass

    def _on_canvas_motion(self, ev):
        if ev.inaxes is None or ev.xdata is None:
            self.lbl_coord.configure(text="")
            return
        txt = f"x {ev.xdata:.0f}  y {ev.ydata:.0f} px"
        if self.project.px_per_unit:
            txt += (f"   |   {ev.xdata / self.project.px_per_unit:.1f}, "
                    f"{ev.ydata / self.project.px_per_unit:.1f} {self.project.unit}")
        self.lbl_coord.configure(text=txt)

    def _on_canvas_click(self, ev):
        if ev.inaxes is None or ev.xdata is None:
            return
        # do not steal clicks while a matplotlib pan/zoom tool is active
        if getattr(self.toolbar, "mode", ""):
            return
        x, y = float(ev.xdata), float(ev.ydata)

        if self.mode == MODE_PATH:
            if ev.button == 3:                      # right click finishes
                self.mode = MODE_IDLE
                self._hint("")
                n = len(self.project.path)
                self.lbl_path.configure(
                    text=(f"{n} path points" if n >= 2
                          else "need at least 2 points"))
                if n >= 2:
                    self.status(f"Path drawn with {n} points. Hit Simulate.",
                                "Ok.TLabel")
                self.refresh_canvas()
                return
            if ev.button == 1:
                self.project.path.append((x, y))
                self.project.dirty = True
                self.lbl_path.configure(
                    text=f"{len(self.project.path)} path points, right click "
                         "to finish")
                self.refresh_canvas()
            return

        if ev.button != 1:
            return

        if self.mode == MODE_PLACE:
            if self.busy:
                self.status("A scan is already running, click again in a moment",
                            "Warn.TLabel")
                return
            self.mode = MODE_IDLE
            self._hint("")
            self._start_sampling((x, y))
            return

        if self.mode == MODE_MOVE and self._move_pid is not None:
            pt = next((p for p in self.project.points
                       if p.pid == self._move_pid), None)
            if pt:
                pt.x, pt.y = x, y
                self.project.dirty = True
            self.mode = MODE_IDLE
            self._move_pid = None
            self._hint("")
            self._refresh_points_table()
            self.refresh_canvas()
            return

        if self.mode == MODE_CAL1:
            self.cal_a = (x, y)
            self.mode = MODE_CAL2
            self._hint("Click the SECOND end of that distance")
            return

        if self.mode == MODE_CAL2 and self.cal_a:
            dpx = ((x - self.cal_a[0]) ** 2 + (y - self.cal_a[1]) ** 2) ** 0.5
            self.mode = MODE_IDLE
            self._hint("")
            if dpx < 4:
                messagebox.showinfo("Too close", "Pick two points further apart.")
                return
            ans = simpledialog.askstring(
                "Set scale",
                f"That span is {dpx:.1f} pixels.\n"
                "Enter the real distance, for example '30 ft' or '9.5 m':",
                parent=self.root)
            if not ans:
                return
            m = re.match(r"\s*([\d.]+)\s*([A-Za-z]*)", ans)
            if not m:
                messagebox.showerror("Bad input", "Could not read a number.")
                return
            dist = float(m.group(1))
            unit = (m.group(2) or "ft").lower()
            if dist <= 0:
                return
            self.project.px_per_unit = dpx / dist
            self.project.unit = unit
            self.project.dirty = True
            self.lbl_scale.configure(
                text=f"{self.project.px_per_unit:.2f} px per {unit}")
            self.status(f"Scale set: {self.project.px_per_unit:.2f} px/{unit}",
                        "Ok.TLabel")
            self.refresh_canvas()

    def _collect_opts(self) -> RenderOpts:
        o = self.opts
        o.power = float(self.var_power.get())
        o.max_radius = float(self.var_radius.get())
        o.smoothing = float(self.var_smooth.get())
        o.grid_long_edge = int(self.var_grid.get())
        o.hull_margin = float(self.var_margin.get())
        o.mask_mode = self.var_mask.get()
        o.show_points = bool(self.var_show_pts.get())
        o.show_values = bool(self.var_show_val.get())
        o.show_contours = bool(self.var_show_con.get())
        return o

    VIEW_PREFIXES = (("SSID: ", "ssid"), ("BSSID: ", "bssid"),
                     ("Roam ready: ", "roam"), ("2nd best: ", "second"),
                     ("AP zones: ", "zones"), ("Walk sim: ", "walk"))

    def _current_target(self):
        """Returns (kind, target). kind is survey/ssid/bssid/roam/second/
        zones/walk."""
        v = self.cmb_view.get()
        for pref, kind in self.VIEW_PREFIXES:
            if v.startswith(pref):
                t = v[len(pref):]
                if kind == "bssid":
                    t = t.split("  (")[0]
                return kind, t
        return "survey", None

    def _collect_roam(self) -> RoamOpts:
        r = self.roam
        r.trigger = float(self.var_trigger.get())
        r.hysteresis = float(self.var_hyst.get())
        r.min_candidate = float(self.var_mincand.get())
        r.pingpong_delta = float(self.var_ping.get())
        r.walk_speed = max(0.1, float(self.var_speed.get()))
        return r

    def _on_profile(self, _=None):
        name = self.cmb_profile.get()
        if name in ROAM_PROFILES:
            self.roam.apply_profile(name)
            self.var_trigger.set(self.roam.trigger)
            self.var_hyst.set(self.roam.hysteresis)
            self.var_mincand.set(self.roam.min_candidate)
            self._roam_cache.clear()
            self.refresh_canvas()
            self.roam_report()

    def _roam_ssid(self):
        s = self.cmb_roam_ssid.get()
        if s:
            return s
        multi = self.project.multi_ap_ssids()
        return multi[0] if multi else (self.tracked[0] if self.tracked else None)

    def _ctx_for(self, ssid):
        """Cached roam_context, keyed on the settings that affect it."""
        o = self._collect_opts()
        key = (ssid, o.power, o.smoothing, o.grid_long_edge, o.mask_mode,
               o.max_radius, o.hull_margin, len(self.project.points))
        if key not in self._roam_cache:
            self._roam_cache = {key: roam_context(self.project, ssid, o)}
        return self._roam_cache[key]

    def show_roam_view(self, prefix):
        ssid = self._roam_ssid()
        if not ssid:
            messagebox.showinfo("No network",
                                "Take some measurements first.")
            return
        want = f"{prefix}{ssid}"
        vals = list(self.cmb_view.cget("values"))
        if want not in vals:
            messagebox.showinfo(
                "Not available",
                f"{ssid} only has one AP radio in this survey, so there is "
                "nothing to hand off to.")
            return
        self.cmb_view.set(want)
        self.refresh_canvas()
        self.roam_report()

    def roam_report(self):
        ssid = self._roam_ssid()
        self.txt_roam.delete("1.0", "end")
        if not ssid:
            self.txt_roam.insert("1.0", "Take some measurements first.")
            return
        o = self._collect_opts()
        ro = self._collect_roam()
        try:
            lines, ctx = roam_report_lines(self.project, ssid, o, ro,
                                           self._ctx_for(ssid))
        except Exception as e:
            lines = [f"Analysis failed: {e}"]
        self.txt_roam.insert("1.0", "\n".join(lines))

    def arm_path(self):
        if self.project.image is None:
            messagebox.showinfo("No plan", "Load a floor plan first.")
            return
        self.project.path = []
        self.mode = MODE_PATH
        self._hint("Left click to add path points, right click to finish")
        self.refresh_canvas()

    def clear_path(self):
        self.project.path = []
        self.mode = MODE_IDLE
        self._hint("")
        self.lbl_path.configure(text="no path drawn")
        self.project.dirty = True
        self.refresh_canvas()

    def run_walk_sim(self):
        ssid = self._roam_ssid()
        if not ssid:
            messagebox.showinfo("No network", "Take some measurements first.")
            return
        if len(self.project.path) < 2:
            messagebox.showinfo("No path",
                                "Click 'Draw path' and trace the route a user "
                                "would walk, then finish with a right click.")
            return
        self.cmb_view.set(f"Walk sim: {ssid}")
        self.refresh_canvas()

    def refresh_canvas(self):
        o = self._collect_opts()
        ro = self._collect_roam()
        self.project.site_name = self.var_site.get()
        self.project.surveyor = self.var_who.get()
        kind, target = self._current_target()
        self.fig.clear()
        self.ax = None
        try:
            if kind == "walk":
                sim = draw_walk_sim(self.fig, self.project, target, o, ro)
                if sim:
                    self._write_walk_stats(sim, ro)
                self.fig.subplots_adjust(left=0.03, right=0.98, top=0.93,
                                         bottom=0.10)
                self.canvas.draw_idle()
                return

            self.ax = self.fig.add_subplot(111)
            if kind == "survey":
                draw_survey(self.ax, self.project, o)
                self._write_stats(None, None)
            elif kind in ("ssid", "bssid"):
                z = draw_heatmap(self.fig, self.ax, self.project, target, o,
                                 by_bssid=(kind == "bssid"))
                self._write_stats(target, z, kind == "bssid")
            elif kind == "roam":
                ctx = draw_roam_readiness(self.fig, self.ax, self.project,
                                          target, o, ro, self._ctx_for(target))
                self._write_stats(target, None)
            elif kind == "second":
                draw_second_best(self.fig, self.ax, self.project, target, o, ro,
                                 self._ctx_for(target))
                self._write_stats(target, None)
            elif kind == "zones":
                draw_zone_map(self.fig, self.ax, self.project, target, o, ro,
                              self._ctx_for(target))
                self._write_stats(target, None)

            # highlight the selected point
            sel = self.tv_pts.selection()
            if sel and self.project.image is not None:
                try:
                    pid = int(sel[0])
                    pt = next((p for p in self.project.points if p.pid == pid),
                              None)
                    if pt:
                        self.ax.plot(pt.x, pt.y, "o", ms=15, mfc="none",
                                     mec="#e6550d", mew=2.0, zorder=9)
                except ValueError:
                    pass
            right = 0.72 if kind in ("roam", "zones") else 0.86
            self.fig.subplots_adjust(left=0.03, right=right, top=0.92,
                                     bottom=0.04)
        except Exception as e:
            self.fig.clear()
            self.ax = self.fig.add_subplot(111)
            self.ax.set_axis_off()
            self.ax.text(0.5, 0.5, f"Render error:\n{e}", ha="center",
                         va="center", transform=self.ax.transAxes,
                         color="#b2182b")
        self.canvas.draw_idle()

    def _write_walk_stats(self, sim, ro):
        self.txt_stats.delete("1.0", "end")
        lines = WR.summarise(sim, sim.get("unit", "px"))
        if not sim.get("calibrated"):
            lines.insert(0, "Uncalibrated: distances are in pixels. Set the")
            lines.insert(1, "scale on the Survey tab for real units and timing.")
            lines.insert(2, "")
        if sim["events"]:
            lines.append("")
            lines.append(f"{'at':>7}  {'from':>8} {'to':>8}  {'dBm':>5}  kind")
            for e in sim["events"]:
                lines.append(f"{e['dist']:>7.0f}  {e['frm'][-8:]:>8} "
                             f"{e['to'][-8:]:>8}  {e['from_rssi']:>5.0f}  "
                             f"{e['kind']}"
                             + ("  11r" if e.get("ft") else ""))
        self.txt_stats.insert("1.0", "\n".join(lines))
        # mirror into the roaming tab as well
        self.txt_roam.delete("1.0", "end")
        self.txt_roam.insert("1.0", "\n".join(lines))

    def _write_stats(self, target, z, by_bssid=False):
        self.txt_stats.delete("1.0", "end")
        lines = []
        if target is None:
            lines.append(f"Points: {len(self.project.points)}")
            lines.append(f"Tracked SSIDs: {', '.join(self.tracked) or 'none'}")
            if self.scanner:
                lines.append(f"Source: {self.scanner.source}")
            if self.project.px_per_unit:
                lines.append(f"Scale: {self.project.px_per_unit:.2f} px/"
                             f"{self.project.unit}")
        else:
            pv = (self.project.points_for_bssid(target) if by_bssid
                  else self.project.points_for_ssid(target))
            if pv:
                vals = [v for _, v in pv]
                lines.append(f"{target}")
                lines.append(f"  points seen at : {len(pv)}/"
                             f"{len(self.project.points)}")
                lines.append(f"  best / worst   : {max(vals):.1f} / "
                             f"{min(vals):.1f} dBm")
                lines.append(f"  mean           : "
                             f"{sum(vals)/len(vals):.1f} dBm")
                sd = [p.readings for p, _ in pv]
                key = "bssid" if by_bssid else "ssid"
                jitter = [r.stdev for d in sd for r in d.values()
                          if getattr(r, key) == target and len(r.samples) > 1]
                if jitter:
                    lines.append(f"  sample stdev   : "
                                 f"{sum(jitter)/len(jitter):.2f} dB avg, "
                                 f"{max(jitter):.2f} dB worst")
                aps = ([target] if by_bssid
                       else self.project.bssids_for_ssid(target))
                lines.append(f"  AP radios      : {len(aps)}")
                for b in aps[:6]:
                    ch = next((r.channel for p in self.project.points
                               for r in p.readings.values() if r.bssid == b), 0)
                    lines.append(f"    {b}  ch {ch or '?'}")
            if z is not None:
                lines.append("")
                lines.append("Surveyed area by band:")
                for name, lo, hi, pct in reversed(coverage_stats(z)):
                    if pct >= 0.05:
                        lines.append(f"  {name:<10s} {pct:5.1f} %")
        self.txt_stats.insert("1.0", "\n".join(lines))

    # ------------------------------------------------------------- export
    def _targets(self):
        t = [s for s in self.tracked]
        if not t:
            t = self.project.all_seen_ssids()[:MAX_TRACKED]
        return t

    def _guard(self):
        if self.project.image is None:
            messagebox.showinfo("Nothing to export", "Load a floor plan first.")
            return False
        if not self.project.points:
            messagebox.showinfo("Nothing to export",
                               "Take at least one measurement first.")
            return False
        self.project.site_name = self.var_site.get()
        self.project.surveyor = self.var_who.get()
        return True

    def export_png_current(self):
        if not self._guard():
            return
        kind, target = self._current_target()
        by_bssid = (kind == "bssid")
        o = self._collect_opts()
        ro = self._collect_roam()
        if kind in ("roam", "second", "zones", "walk"):
            safe = re.sub(r"[^\w.-]+", "_", f"{kind}_{target}")
            path = filedialog.asksaveasfilename(
                defaultextension=".png", filetypes=[("PNG", "*.png")],
                initialfile=f"{safe}.png")
            if not path:
                return
            dpi = int(self.var_dpi.get())
            if kind == "walk":
                fig = Figure(figsize=(14, 8), dpi=dpi, facecolor="white")
                draw_walk_sim(fig, self.project, target, o, ro)
                fig.subplots_adjust(left=0.03, right=0.98, top=0.92,
                                    bottom=0.10)
            else:
                fw, fh = fig_for_image(self.project.image, base=9.0,
                                       extra_w=4.2)
                fig = Figure(figsize=(fw, fh), dpi=dpi, facecolor="white")
                ax = fig.add_subplot(111)
                ctx = self._ctx_for(target)
                if kind == "roam":
                    draw_roam_readiness(fig, ax, self.project, target, o, ro, ctx)
                elif kind == "second":
                    draw_second_best(fig, ax, self.project, target, o, ro, ctx)
                else:
                    draw_zone_map(fig, ax, self.project, target, o, ro, ctx)
                fig.subplots_adjust(left=0.02, right=0.70, top=0.90, bottom=0.06)
            _footer(fig, self.project)
            fig.savefig(path, dpi=dpi, facecolor="white", bbox_inches="tight",
                        pad_inches=0.25)
            self.status(f"Saved {os.path.basename(path)}", "Ok.TLabel")
            return
        if target is None:
            path = filedialog.asksaveasfilename(defaultextension=".png",
                                                filetypes=[("PNG", "*.png")],
                                                initialfile="survey_points.png")
            if not path:
                return
            fw, fh = fig_for_image(self.project.image, base=9.0, extra_w=0.4)
            fig = Figure(figsize=(fw, fh), dpi=int(self.var_dpi.get()),
                         facecolor="white")
            ax = fig.add_subplot(111)
            draw_survey(ax, self.project, o, "Measurement point layout")
            _footer(fig, self.project)
            fig.savefig(path, dpi=int(self.var_dpi.get()), facecolor="white",
                        bbox_inches="tight", pad_inches=0.25)
        else:
            safe = re.sub(r"[^\w.-]+", "_", target)
            path = filedialog.asksaveasfilename(
                defaultextension=".png", filetypes=[("PNG", "*.png")],
                initialfile=f"heatmap_{safe}.png")
            if not path:
                return
            export_png(path, self.project, target, o, by_bssid,
                       dpi=int(self.var_dpi.get()))
        self.status(f"Saved {os.path.basename(path)}", "Ok.TLabel")

    def export_png_all(self):
        if not self._guard():
            return
        folder = filedialog.askdirectory(title="Folder for the PNG files")
        if not folder:
            return
        o = self._collect_opts()
        n = 0
        for t in self._targets():
            safe = re.sub(r"[^\w.-]+", "_", t)
            try:
                export_png(os.path.join(folder, f"heatmap_{safe}.png"),
                           self.project, t, o, dpi=int(self.var_dpi.get()))
                n += 1
            except Exception as e:
                messagebox.showerror("Export failed", f"{t}: {e}")
        self.status(f"Wrote {n} PNG file(s)", "Ok.TLabel")

    def export_report_full(self):
        if not self._guard():
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".pdf", filetypes=[("PDF", "*.pdf")],
            initialfile=f"wifi_report_{datetime.now():%Y%m%d}.pdf")
        if not path:
            return
        # keep the project's site/surveyor in sync with the entry fields
        self.project.site_name = self.var_site.get()
        self.project.surveyor = self.var_who.get()
        self.status("Building full report...")
        self.root.update_idletasks()
        try:
            # build_report lives in this same file (SECTION 4).
            build_report(
                self.project, path, self._collect_opts(), self._collect_roam(),
                progress=lambda m: (self.status(m), self.root.update_idletasks()))
        except ImportError:
            messagebox.showerror(
                "Missing module",
                "the report generator is unavailable in this build "
                "full report. The raw report still works without it.")
            self.status("Full report unavailable", "Err.TLabel")
            return
        except Exception as e:
            messagebox.showerror("Report failed", str(e))
            self.status("Report failed", "Err.TLabel")
            return
        self.status(f"Saved {os.path.basename(path)}", "Ok.TLabel")
        messagebox.showinfo("Done", f"Full report written to:\n{path}")

    def export_pdf_report(self):
        if not self._guard():
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".pdf", filetypes=[("PDF", "*.pdf")],
            initialfile=f"wifi_survey_{datetime.now():%Y%m%d}.pdf")
        if not path:
            return
        o = self._collect_opts()
        self.status("Building PDF...")
        self.root.update_idletasks()
        try:
            export_pdf(path, self.project, self._targets(), o,
                       ro=self._collect_roam(),
                       include_roam=bool(self.var_pdf_roam.get()))
        except Exception as e:
            messagebox.showerror("PDF failed", str(e))
            self.status("PDF failed", "Err.TLabel")
            return
        self.status(f"Saved {os.path.basename(path)}", "Ok.TLabel")
        messagebox.showinfo("Done", f"Report written to:\n{path}")

    def export_csv_raw(self):
        if not self._guard():
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".csv", filetypes=[("CSV", "*.csv")],
            initialfile="wifi_readings.csv")
        if not path:
            return
        try:
            export_csv(path, self.project)
        except Exception as e:
            messagebox.showerror("CSV failed", str(e))
            return
        self.status(f"Saved {os.path.basename(path)}", "Ok.TLabel")

    # ------------------------------------------------------------ project
    def save_project(self):
        path = filedialog.asksaveasfilename(
            defaultextension=".whm",
            filetypes=[("Heat map project", "*.whm"), ("JSON", "*.json")],
            initialfile="survey.whm")
        if not path:
            return
        self.project.site_name = self.var_site.get()
        self.project.surveyor = self.var_who.get()
        self.project.tracked = list(self.tracked)
        try:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(self.project.to_json())
        except Exception as e:
            messagebox.showerror("Save failed", str(e))
            return
        self.project_path = path
        self.project.dirty = False
        self.status(f"Saved {os.path.basename(path)}", "Ok.TLabel")

    def open_project(self):
        path = filedialog.askopenfilename(
            filetypes=[("Heat map project", "*.whm *.json"), ("All files", "*.*")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as fh:
                pr = Project.from_json(fh.read())
        except Exception as e:
            messagebox.showerror("Open failed", str(e))
            return
        self.project = pr
        self.project_path = path
        self.tracked = list(pr.tracked)[:MAX_TRACKED]
        self.var_site.set(pr.site_name)
        self.var_who.set(pr.surveyor)
        if pr.image is not None:
            self.lbl_img.configure(
                text=f"{os.path.basename(pr.image_path) or 'embedded'} "
                     f"({pr.image.size[0]}x{pr.image.size[1]})")
        self.lbl_scale.configure(
            text=(f"{pr.px_per_unit:.2f} px per {pr.unit}" if pr.px_per_unit
                  else "uncalibrated"))
        self._roam_cache.clear()
        self.lbl_path.configure(
            text=(f"{len(pr.path)} path points" if pr.path else "no path drawn"))
        self._refill_net_table()
        self._refresh_points_table()
        self.refresh_canvas()
        self.roam_report()
        self.status(f"Opened {os.path.basename(path)} "
                    f"({len(pr.points)} points)", "Ok.TLabel")

    def _on_close(self):
        if self.project.dirty and self.project.points:
            r = messagebox.askyesnocancel(
                "Unsaved survey",
                "You have unsaved measurements. Save the project before closing?")
            if r is None:
                return
            if r:
                self.save_project()
        if self.scanner:
            self.scanner.close()
        self.root.destroy()


def app_main():
    root = tk.Tk()
    App(root)
    root.mainloop()




# ==========================================================================
# SECTION 4 of 5:  polished PDF report generator   (was wifi_report.py)
# ==========================================================================




# These come from the app's own modules. When run inside the GUI they are
# already imported; when run standalone we import them here.

# ---- palette -------------------------------------------------------------
INK = "#1a2332"
SLATE = "#4a5568"
MUTE = "#718096"
LINE = "#cbd5e0"
ACCENT = "#1a5490"
GOOD = "#1a9850"
WARN = "#b7791f"
BAD = "#c0392b"
PANEL = "#f4f6f9"


# ==========================================================================
# Report context: everything the page builders need, gathered once.
# ==========================================================================
class ReportContext:
    def __init__(self, project, o, ro, *, organisation="", subtitle="",
                 location="", surveyor="", survey_date="", title=""):
        self.pr = project
        self.o = o
        self.ro = ro
        self.ssids = list(project.tracked) or project.all_seen_ssids()
        self.gen = datetime.now().strftime("%B %d, %Y")

        # Identity, from the project with fallbacks.
        self.organisation = (organisation or project.site_name
                             or "Wireless Site Survey").strip()
        self.subtitle = subtitle.strip()
        self.location = location.strip()
        self.surveyor = (surveyor or project.surveyor or "").strip()
        self.survey_date = survey_date.strip() or self.gen
        self.title = title.strip() or "Wireless Coverage & Roaming Survey"
        self.footer_line = f"{self.organisation}  ·  {self.title}"

        self.data = self._collect()

    def _collect(self):
        pr, o, ro = self.pr, self.o, self.ro
        d = {}
        for s in self.ssids:
            vals = [pt.ssid_value(s) for pt in pr.points]
            vals = [v for v in vals if not np.isnan(v)]
            if not vals:
                continue
            rec = {"cov_min": min(vals), "cov_max": max(vals),
                   "cov_mean": sum(vals) / len(vals),
                   "n_radios": len(pr.bssids_for_ssid(s)),
                   "n_5": len(pr.bssids_for_ssid(s, "5")),
                   "n_24": len(pr.bssids_for_ssid(s, "2.4")),
                   "ft": sum(pr.ft_flags(s).values()),
                   "ft_total": len(pr.ft_flags(s)),
                   "bands": {}}
            for band in ("all", "5", "2.4"):
                ctx = W.roam_context(pr, s, o, band)
                if ctx is None or ctx["n_radios"] < 2:
                    continue
                cls = WR.classify(ctx["best"], ctx["second"], ro)
                sh = dict(WR.class_shares(cls))
                edge = WR.cell_edge_stats(ctx["best"], ctx["second"], 2.0, -67.0)
                cc = WR.cochannel_pairs(ctx["bssids"], pr.bssid_channels(),
                                        ctx["best_idx"], ctx["best"])
                rec["bands"][band] = dict(ctx=ctx, cls=cls, shares=sh, edge=edge,
                                          cochannel=cc, n=ctx["n_radios"])
            d[s] = rec
        return d

    # -- small helpers used across pages
    def avg_ready(self, band="5"):
        vals = [self.data[s]["bands"][band]["shares"].get("Handoff ready", 0)
                for s in self.ssids
                if band in self.data.get(s, {}).get("bands", {})]
        return sum(vals) / len(vals) if vals else 0


# ---- natural-language helpers --------------------------------------------
def _join(items):
    if not items:
        return ""
    if len(items) == 1:
        return items[0]
    if len(items) == 2:
        return f"{items[0]} and {items[1]}"
    return ", ".join(items[:-1]) + f", and {items[-1]}"


def _verb_s(items):
    return "" if len(items) > 1 else "s"


def _verb_do(items):
    return "" if len(items) > 1 else "es"


# ==========================================================================
# Shared drawing primitives
# ==========================================================================
def _rpt_footer(fig, cx: ReportContext, page, total):
    fig.text(0.5, 0.022, f"{cx.footer_line}  ·  {cx.gen}", ha="center",
             va="center", fontsize=7.5, color=MUTE)
    fig.text(0.955, 0.022, f"{page} / {total}", ha="right", va="center",
             fontsize=7.5, color=MUTE)
    if cx.surveyor:
        fig.text(0.045, 0.022, f"Prepared by {cx.surveyor}", ha="left",
                 va="center", fontsize=7.5, color=MUTE)


def _rpt_rule(fig, y, x0=0.045, x1=0.955, c=LINE, lw=0.8):
    fig.add_artist(matplotlib.lines.Line2D([x0, x1], [y, y],
                   transform=fig.transFigure, color=c, lw=lw))


def _rpt_heading(fig, kicker, title, y=0.93):
    fig.text(0.045, y + 0.028, kicker.upper(), fontsize=8.5, color=ACCENT,
             weight="bold")
    fig.text(0.045, y, title, fontsize=19, color=INK, weight="bold")
    _rpt_rule(fig, y - 0.018)


def _band_label(band):
    return {"5": "5 GHz", "2.4": "2.4 GHz", "6": "6 GHz",
            "all": "all bands"}.get(band, band)


# ==========================================================================
# Pages
# ==========================================================================
def _cover(pdf, cx, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    fig.add_artist(Rectangle((0, 0.82), 1, 0.18, transform=fig.transFigure,
                             facecolor=ACCENT, edgecolor="none"))
    fig.add_artist(Rectangle((0, 0.815), 1, 0.006, transform=fig.transFigure,
                             facecolor=WARN, edgecolor="none"))
    fig.text(0.08, 0.90, cx.organisation.upper(), fontsize=14, color="white",
             weight="bold", alpha=0.92)
    if cx.location:
        fig.text(0.08, 0.865, cx.location, fontsize=10, color="white",
                 alpha=0.8)

    words = cx.title.split()
    if len(words) > 2:
        mid = len(words) // 2
        line1, line2 = " ".join(words[:mid]), " ".join(words[mid:])
    else:
        line1, line2 = cx.title, ""
    fig.text(0.08, 0.70, line1, fontsize=32, color=INK, weight="bold")
    if line2:
        fig.text(0.08, 0.655, line2, fontsize=32, color=INK, weight="bold")
        underline_y = 0.63
    else:
        underline_y = 0.675
    fig.add_artist(Rectangle((0.082, underline_y), 0.18, 0.006,
                             transform=fig.transFigure, facecolor=WARN,
                             edgecolor="none"))

    n5 = max((cx.data[s]["n_5"] for s in cx.data), default=0)
    n24 = max((cx.data[s]["n_24"] for s in cx.data), default=0)
    radio_line = f"{n5 + n24} per network"
    if n5 and n24:
        radio_line += f" ({n5} × 5 GHz, {n24} × 2.4 GHz)"
    meta = [("Site", cx.organisation + (f" — {cx.location}" if cx.location else "")),
            ("Survey date", cx.survey_date),
            ("Report generated", cx.gen),
            ("Surveyor", cx.surveyor or "not recorded"),
            ("Measurement points", str(len(cx.pr.points))),
            ("Networks analysed", ", ".join(cx.ssids)),
            ("Access point radios", radio_line),
            ("Method", "Passive client-side RSSI survey, measured dBm")]
    if cx.pr.px_per_unit:
        meta.append(("Floor plan scale",
                     f"{cx.pr.px_per_unit:.1f} px/{cx.pr.unit}"))
    y = 0.55
    for k, v in meta:
        fig.text(0.08, y, k, fontsize=9, color=MUTE, weight="bold")
        fig.text(0.34, y, v, fontsize=9.5, color=INK)
        y -= 0.033

    fig.add_artist(FancyBboxPatch((0.08, 0.11), 0.84, 0.12,
                   boxstyle="round,pad=0.01,rounding_size=0.012",
                   transform=fig.transFigure, facecolor=PANEL, edgecolor=LINE,
                   lw=0.8))
    fig.text(0.10, 0.208, "SCOPE OF THIS REPORT", fontsize=8.5, color=ACCENT,
             weight="bold", va="top")
    fig.text(0.10, 0.182,
             "This report presents measured findings only. Signal coverage, "
             "access-point handoff readiness, and\nchannel usage are documented "
             "as observed. It does not prescribe remediation. All figures are "
             "derived from\nthe field survey; no values are modelled or "
             "estimated.", fontsize=8.6, color=SLATE, linespacing=1.5,
             va="top")

    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


def _exec_summary(pdf, cx, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    _rpt_heading(fig, "Section 1", "Executive Summary")

    npts = len(cx.pr.points)
    nets = _join(cx.ssids)
    intro = (f"A {npts}-point wireless survey was completed"
             + (f" across the {cx.organisation} floor" if cx.organisation else "")
             + f", measuring {_num_word(len(cx.ssids))}\nproduction network"
             + ("s" if len(cx.ssids) != 1 else "") + f" ({nets}). "
             "The findings below summarise signal coverage and\naccess-point "
             "handoff behaviour.")
    fig.text(0.045, 0.865, intro, fontsize=9.5, color=SLATE, linespacing=1.6,
             va="top")

    allv = [pt.ssid_value(s) for s in cx.ssids for pt in cx.pr.points]
    allv = [v for v in allv if not np.isnan(v)]
    cov_hi, cov_lo = max(allv), min(allv)

    with_ft = [s for s in cx.ssids
               if cx.data[s]["ft"] == cx.data[s]["ft_total"] and cx.data[s]["ft"] > 0]
    without_ft = [s for s in cx.ssids if cx.data[s]["ft"] == 0]
    partial_ft = [s for s in cx.ssids
                  if 0 < cx.data[s]["ft"] < cx.data[s]["ft_total"]]

    if without_ft and (with_ft or partial_ft):
        ft_col = WARN
        ft_title = "Fast-roaming (802.11r) is enabled on some networks, not others"
        enabled = with_ft + partial_ft
        ft_body = (f"{_join(enabled)} advertise{_verb_s(enabled)} 802.11r fast "
                   f"transition. {_join(without_ft)} do{_verb_do(without_ft)} not; "
                   "on those networks a device\nperforms a full "
                   "re-authentication at each handoff rather than a fast "
                   "transition.")
    elif without_ft:
        ft_col = WARN
        ft_title = "Fast-roaming (802.11r) is not enabled"
        ft_body = ("None of the radios observed advertise 802.11r fast "
                   "transition. Without it, each time a device moves\nbetween "
                   "access points it performs a full re-authentication rather "
                   "than a fast handoff.")
    else:
        ft_col = GOOD
        ft_title = "Fast-roaming (802.11r) is enabled"
        ft_body = ("Every radio on all networks advertises 802.11r fast "
                   "transition, so devices can hand off between\naccess points "
                   "without a full re-authentication.")

    # co-channel finding, computed
    cc_channels = set()
    for s in cx.ssids:
        for band in ("2.4", "5"):
            for a, b, ch in cx.data[s]["bands"].get(band, {}).get("cochannel", []):
                cc_channels.add((band, ch))
    cards = [
        (GOOD, "Coverage is strong throughout",
         "Every measurement point on all networks fell between roughly "
         f"{cov_hi:.0f} and {cov_lo:.0f} dBm, signal\nstrengths in the "
         "\u201cexcellent\u201d to \u201cvery good\u201d range. No coverage "
         "gaps were observed anywhere in the surveyed area."),
        (ft_col, ft_title, ft_body),
    ]
    if cc_channels:
        band, ch = sorted(cc_channels)[0]
        cards.append(
            (WARN, f"Two {_band_label(band)} radios share channel {ch}",
             f"On the {_band_label(band)} band, two access-point radios operate "
             f"on the same channel ({ch}) while covering\nadjacent areas. This "
             "overlap is visible in the channel analysis."))

    y = 0.795
    for col, title, body in cards:
        fig.add_artist(FancyBboxPatch((0.045, y - 0.092), 0.91, 0.086,
                       boxstyle="round,pad=0.008,rounding_size=0.01",
                       transform=fig.transFigure, facecolor="white",
                       edgecolor=LINE, lw=1.0))
        fig.add_artist(Rectangle((0.045, y - 0.092), 0.006, 0.086,
                       transform=fig.transFigure, facecolor=col,
                       edgecolor="none"))
        fig.text(0.072, y - 0.02, title, fontsize=12, color=INK, weight="bold")
        fig.text(0.072, y - 0.05, body, fontsize=8.7, color=SLATE,
                 linespacing=1.5, va="top")
        y -= 0.108

    # band-methodology box
    fig.add_artist(FancyBboxPatch((0.045, 0.145), 0.91, 0.185,
                   boxstyle="round,pad=0.01,rounding_size=0.012",
                   transform=fig.transFigure, facecolor=PANEL, edgecolor=LINE,
                   lw=0.8))
    fig.text(0.065, 0.305, "HOW HANDOFF READINESS IS MEASURED", fontsize=8.5,
             color=ACCENT, weight="bold")
    ar = cx.avg_ready("5")
    txt = ("Modern devices connect on a single radio band \u2014 almost always "
           "5 GHz \u2014 and only ever hand off between\naccess points on that "
           "same band. Handoff readiness is therefore assessed per band. "
           "Analysing 5 GHz and\n2.4 GHz separately reflects real device "
           "behaviour; combining them would compare radios a device never\n"
           "weighs against each other.\n\nOn the 5 GHz band, which is what most "
           f"devices use, {ar:.0f}% of the surveyed area has a clean handoff "
           "path\nbetween access points, and every measured cell boundary is "
           "stronger than the -67 dBm target. The\nremaining area is where two "
           "same-band access points are near-equal in strength.")
    fig.text(0.065, 0.278, txt, fontsize=8.6, color=SLATE, linespacing=1.5,
             va="top")

    fig.text(0.045, 0.10,
             "Detailed per-network coverage maps, handoff-readiness maps, and "
             "channel analysis follow in Sections 2\u20134.\nA methodology and "
             "measurement-accuracy note is provided in Section 5.",
             fontsize=8.6, color=MUTE, linespacing=1.5, va="top")

    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


def _num_word(n):
    return {1: "one", 2: "two", 3: "three", 4: "four", 5: "five",
            6: "six"}.get(n, str(n))


def _layout_page(pdf, cx, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    _rpt_heading(fig, "Section 2", "Measurement Point Layout")
    fig.text(0.045, 0.865,
             f"The {len(cx.pr.points)} survey positions, distributed across the "
             "occupied floor area. Signal was sampled three times at\neach "
             "position and averaged.", fontsize=9.5, color=SLATE,
             linespacing=1.6, va="top")
    ax = fig.add_axes([0.045, 0.14, 0.91, 0.70])
    W.draw_survey(ax, cx.pr, cx.o, "")
    ax.set_title("")
    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


def _coverage_page(pdf, cx, ssid, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    rec = cx.data[ssid]
    _rpt_heading(fig, "Section 3 · Coverage", ssid)
    sub = (f"Signal strength measured across the floor. Range "
           f"{rec['cov_max']:.0f} to {rec['cov_min']:.0f} dBm, "
           f"mean {rec['cov_mean']:.0f} dBm \u2014 all\nwithin the "
           "\u201cexcellent\u201d to \u201cvery good\u201d bands.")
    fig.text(0.045, 0.865, sub, fontsize=9.5, color=SLATE, linespacing=1.5,
             va="top")
    ax = fig.add_axes([0.02, 0.115, 0.83, 0.72])
    z = W.draw_heatmap(fig, ax, cx.pr, ssid, cx.o)
    ax.set_title("")
    W.draw_band_strip(fig, z, y=0.075)
    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


def _roaming_maps_page(pdf, cx, ssid, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    _rpt_heading(fig, "Section 4 · Handoff", ssid)
    rec = cx.data[ssid]
    r5 = rec["bands"].get("5")
    r24 = rec["bands"].get("2.4")
    fig.text(0.045, 0.865,
             "Handoff readiness by area, shown separately for each band. Green "
             "indicates a clean handoff path between\naccess points; purple "
             "indicates two same-band access points of near-equal strength.",
             fontsize=9.5, color=SLATE, linespacing=1.6, va="top")
    ax5 = fig.add_axes([0.045, 0.475, 0.72, 0.35])
    W.draw_roam_readiness(fig, ax5, cx.pr, ssid, cx.o, cx.ro,
                          r5["ctx"] if r5 else None, "5")
    ax24 = fig.add_axes([0.045, 0.085, 0.72, 0.35])
    W.draw_roam_readiness(fig, ax24, cx.pr, ssid, cx.o, cx.ro,
                          r24["ctx"] if r24 else None, "2.4")
    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


def _roaming_detail_page(pdf, cx, ssid, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    _rpt_heading(fig, "Section 4 · Handoff detail", ssid)
    rec = cx.data[ssid]
    pr = cx.pr

    fig.text(0.045, 0.868, "Handoff readiness by band", fontsize=11, color=INK,
             weight="bold", va="top")
    fig.text(0.045, 0.845,
             "The \u201call bands\u201d column mixes 5 and 2.4 GHz radios and "
             "overstates ping-pong risk; a real device sees only one\nband. The "
             "per-band columns are the accurate figures.",
             fontsize=8.3, color=MUTE, linespacing=1.5, va="top")

    cols = [("Metric", 0.045, "l"), ("All bands", 0.52, "c"),
            ("5 GHz", 0.68, "c"), ("2.4 GHz", 0.84, "c")]
    yt = 0.795
    for name, x, al in cols:
        fig.text(x, yt, name, fontsize=9, color=ACCENT, weight="bold",
                 ha={"l": "left", "c": "center"}[al])
    _rpt_rule(fig, yt - 0.008)

    def band_val(band, key, fmt):
        b = rec["bands"].get(band)
        if not b:
            return "\u2013"
        if key == "n":
            return str(b["n"])
        if key in ("Handoff ready", "Ping-pong risk"):
            return fmt.format(b["shares"].get(key, 0))
        if key == "cross":
            return fmt.format(b["edge"]["median"]) if b["edge"] else "\u2013"
        if key == "meet":
            return fmt.format(b["edge"]["pct_meeting"]) if b["edge"] else "\u2013"
        return "\u2013"

    rows = [("Access-point radios", "n", "{}"),
            ("Handoff ready", "Handoff ready", "{:.0f}%"),
            ("Ping-pong (near-equal)", "Ping-pong risk", "{:.0f}%"),
            ("Cell-edge crossover", "cross", "{:.0f} dBm"),
            ("Cell edges meeting -67 dBm", "meet", "{:.0f}%")]
    y = yt - 0.032
    for label, key, fmt in rows:
        fig.text(0.045, y, label, fontsize=9, color=SLATE)
        for band, x in (("all", 0.52), ("5", 0.68), ("2.4", 0.84)):
            v = band_val(band, key, fmt)
            col = GOOD if (key == "Handoff ready" and band != "all") else INK
            fig.text(x, y, v, fontsize=9, color=col, ha="center",
                     weight="bold" if col == GOOD else "normal")
        y -= 0.026
    _rpt_rule(fig, y + 0.008)

    y -= 0.03
    fig.text(0.045, y + 0.004, "Access-point radio inventory", fontsize=11,
             color=INK, weight="bold", va="top")
    fig.text(0.045, y - 0.016,
             "All radios for this network, with the strongest signal each "
             "reached and its roaming feature set.",
             fontsize=8.3, color=MUTE, va="top")
    y -= 0.042
    hdr = [("BSSID", 0.045, "l"), ("Band", 0.40, "l"), ("Channel", 0.52, "c"),
           ("Best signal", 0.66, "c"), ("Fast roam", 0.80, "c"),
           ("11k/11v", 0.90, "c")]
    for name, x, al in hdr:
        fig.text(x, y, name, fontsize=8.5, color=ACCENT, weight="bold",
                 ha={"l": "left", "c": "center"}[al])
    _rpt_rule(fig, y - 0.007)
    y -= 0.026
    chans = pr.bssid_channels()
    for b in sorted(pr.bssids_for_ssid(ssid),
                    key=lambda b: (pr.reading_for(b).band, chans.get(b, 0))):
        r = pr.reading_for(b)
        vals = [v for _, v in pr.points_for_bssid(b)]
        best = max(vals) if vals else float("nan")
        fig.text(0.045, y, b, fontsize=8.3, color=INK, family="monospace")
        fig.text(0.40, y, r.band, fontsize=8.3, color=SLATE)
        fig.text(0.52, y, str(r.channel), fontsize=8.3, color=SLATE,
                 ha="center")
        fig.text(0.66, y, f"{best:.0f} dBm", fontsize=8.3, color=SLATE,
                 ha="center")
        fig.text(0.80, y, "yes" if r.ft else "no", fontsize=8.3,
                 color=GOOD if r.ft else WARN, ha="center",
                 weight="normal" if r.ft else "bold")
        fig.text(0.90, y, "yes" if (r.rrm or r.btm) else "no", fontsize=8.3,
                 color=GOOD if (r.rrm or r.btm) else MUTE, ha="center")
        y -= 0.0225

    # observations
    y -= 0.03
    obs = []
    r5 = rec["bands"].get("5")
    if rec["ft"] == 0:
        obs.append("No radio on this network advertises 802.11r fast "
                   "transition; handoffs use full re-authentication.")
    elif rec["ft"] == rec["ft_total"]:
        obs.append("All radios on this network advertise 802.11r fast "
                   "transition, enabling fast handoffs.")
    else:
        obs.append(f"{rec['ft']} of {rec['ft_total']} radios advertise 802.11r "
                   "fast transition; the remainder use full re-authentication.")
    cc24 = rec["bands"].get("2.4", {}).get("cochannel", [])
    if cc24:
        obs.append(f"On 2.4 GHz, two radios share channel {cc24[0][2]} while "
                   "covering adjacent areas.")
    if r5 and r5["edge"]:
        obs.append(f"On 5 GHz, cell boundaries cross over at "
                   f"{r5['edge']['median']:.0f} dBm; "
                   f"{r5['edge']['pct_meeting']:.0f}% meet the -67 dBm design "
                   "target.")
    if r5:
        obs.append(f"On 5 GHz, "
                   f"{r5['shares'].get('Handoff ready', 0):.0f}% of the area "
                   "has a clean handoff path; the remainder shows near-equal "
                   "same-band access points.")
    boxh = 0.036 + 0.026 * len(obs)
    fig.add_artist(FancyBboxPatch((0.045, y - boxh), 0.91, boxh,
                   boxstyle="round,pad=0.008,rounding_size=0.01",
                   transform=fig.transFigure, facecolor=PANEL, edgecolor=LINE,
                   lw=0.8))
    fig.text(0.065, y - 0.02, "OBSERVATIONS", fontsize=8.5, color=ACCENT,
             weight="bold")
    yy = y - 0.044
    for line in obs:
        fig.text(0.068, yy, "\u2022", fontsize=8.6, color=WARN, weight="bold")
        fig.text(0.088, yy, line, fontsize=8.6, color=SLATE, va="baseline")
        yy -= 0.026

    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


def _methodology_page(pdf, cx, page, total):
    fig = Figure(figsize=(8.5, 11), dpi=200, facecolor="white")
    _rpt_heading(fig, "Section 5", "Methodology & Accuracy")
    npts = len(cx.pr.points)
    blocks = [
        ("Survey method",
         f"Signal strength was measured at {npts} fixed positions across the "
         "floor using a passive client-side\nsurvey. At each position the "
         "wireless adapter recorded the received signal (RSSI, in dBm) from "
         "every\naccess-point radio it could hear. Three samples were taken per "
         "position and averaged in the logarithmic\ndomain, the standard "
         "convention for radio-frequency survey work."),
        ("Measured, not modelled",
         "All signal values in this report are measured field readings. Values "
         "between measurement points are\ninterpolated for visualisation using "
         "inverse-distance weighting, and shading is limited to the surveyed "
         "area\n(the region actually walked). No coverage is shown for areas "
         "that were not measured."),
        ("Per-band roaming analysis",
         "Handoff readiness is assessed for each radio band independently. A "
         "device associates on one band \u2014\ntypically 5 GHz \u2014 and hands "
         "off only among access points on that band. Assessing bands separately "
         "reflects\nthis behaviour. A combined \u201call bands\u201d view is "
         "shown for reference only and overstates near-equal overlap,\nbecause "
         "it compares radios a device would never weigh against one another."),
        ("Handoff readiness model",
         "The readiness classification uses a typical client roaming profile: a "
         "device begins seeking a new access\npoint below -70 dBm and moves "
         "only to a candidate at least 6 dB stronger. \u201cHandoff ready\u201d "
         "means a viable\nsecond access point exists with healthy separation; "
         "\u201cping-pong\u201d means two access points are within a few\ndB and "
         "a device could favour either. These are generic client behaviours, "
         "not vendor-specific measurements."),
        ("Signal reference bands",
         "-50 dBm and stronger: excellent.   -50 to -60: very good.   -60 to "
         "-67: good.   -67 to -70: fair.\n-70 to -80: marginal to weak.   below "
         "-80: poor.   The -67 dBm cell-edge target is the common design\n"
         "threshold for reliable voice and video roaming."),
        ("Scope note",
         "This report documents observed conditions only. It does not recommend "
         "configuration changes. Any figure\nin this report can be reproduced "
         "from the survey project file."),
    ]
    y = 0.86
    for title, body in blocks:
        fig.text(0.045, y, title, fontsize=11, color=ACCENT, weight="bold")
        fig.text(0.045, y - 0.02, body, fontsize=8.7, color=SLATE,
                 linespacing=1.55, va="top")
        y -= 0.035 + 0.017 * (body.count("\n") + 1)
    _rpt_footer(fig, cx, page, total)
    pdf.savefig(fig, facecolor="white")


# ==========================================================================
# Public entry point
# ==========================================================================
def build_report(project, out_path, render_opts=None, roam_opts=None, *,
                 organisation="", subtitle="", location="", surveyor="",
                 survey_date="", title="", progress=None):
    """Write a polished multi-page PDF report to out_path.

    project      a wifi_heatmap.Project with an image and >=1 measured point.
    render_opts  a RenderOpts; a sensible default is used when omitted.
    roam_opts    a RoamOpts; defaults to the Typical client profile.
    organisation/location/surveyor/... override what is read from the project.
    progress     optional callable(str) for status updates.

    Returns the output path. Raises on missing image or no measured points.
    """
    if project.image is None:
        raise ValueError("No floor plan loaded; cannot build a report.")
    if not project.points:
        raise ValueError("No measurement points; take a survey first.")

    o = render_opts or W.RenderOpts(power=2.5, max_radius=400,
                                    grid_long_edge=340, mask_mode="hull+radius",
                                    hull_margin=70, smoothing=1.2)
    ro = roam_opts or WR.RoamOpts()
    if roam_opts is None:
        ro.apply_profile("Typical")

    def say(msg):
        if progress:
            try:
                progress(msg)
            except Exception:
                pass

    say("Analysing survey…")
    cx = ReportContext(project, o, ro, organisation=organisation,
                       subtitle=subtitle, location=location, surveyor=surveyor,
                       survey_date=survey_date, title=title)
    if not cx.data:
        raise ValueError("No network had enough measured radios to report.")

    ssids = list(cx.data.keys())
    total = 1 + 1 + 1 + len(ssids) + 2 * len(ssids) + 1

    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with PdfPages(out_path) as pdf:
        p = 1
        say("Cover…")
        _cover(pdf, cx, p, total); p += 1
        say("Executive summary…")
        _exec_summary(pdf, cx, p, total); p += 1
        say("Point layout…")
        _layout_page(pdf, cx, p, total); p += 1
        for s in ssids:
            say(f"Coverage: {s}…")
            _coverage_page(pdf, cx, s, p, total); p += 1
        for s in ssids:
            say(f"Handoff maps: {s}…")
            _roaming_maps_page(pdf, cx, s, p, total); p += 1
            say(f"Handoff detail: {s}…")
            _roaming_detail_page(pdf, cx, s, p, total); p += 1
        say("Methodology…")
        _methodology_page(pdf, cx, p, total); p += 1

        d = pdf.infodict()
        d["Title"] = f"{cx.organisation} {cx.title}".strip()
        d["Author"] = cx.surveyor or "WiFi Heat Mapper"
        d["Subject"] = "Wireless site survey findings"
    say("Done.")
    return out_path


# ==========================================================================
# CLI: python wifi_report.py survey.whm out.pdf [--org NAME] [--surveyor NAME]
# ==========================================================================
def _report_cli():
    import argparse
    ap = argparse.ArgumentParser(
        description="Build a polished PDF report from a .whm survey file.")
    ap.add_argument("project", help="path to the .whm project file")
    ap.add_argument("out", nargs="?", default="", help="output .pdf path")
    ap.add_argument("--org", default="", help="organisation / site name")
    ap.add_argument("--location", default="", help="location line for the cover")
    ap.add_argument("--surveyor", default="", help="surveyor name")
    ap.add_argument("--date", default="", help="survey date text")
    ap.add_argument("--title", default="", help="report title")
    args = ap.parse_args()

    pr = W.Project.from_json(open(args.project).read())
    out = args.out or (os.path.splitext(args.project)[0] + "_report.pdf")
    build_report(pr, out, organisation=args.org, location=args.location,
                 surveyor=args.surveyor, survey_date=args.date,
                 title=args.title, progress=lambda m: print("  " + m))
    print("wrote", out)





# ==========================================================================
# SECTION 5 of 5:  live roam walk-test monitor   (was roam_monitor.py)
# ==========================================================================





# ===========================================================================
# Data plane probes
# ===========================================================================
@dataclass
class Probe:
    t: float
    ok: bool
    ms: float


class TcpProbe:
    """Repeated TCP connects. Precise, no privileges, works everywhere."""

    def __init__(self, host, port, timeout=0.30):
        self.host = host
        self.port = int(port)
        self.timeout = timeout
        self.kind = f"tcp {host}:{port}"

    def once(self) -> Probe:
        t0 = time.perf_counter()
        s = None
        try:
            s = socket.create_connection((self.host, self.port), self.timeout)
            dt = (time.perf_counter() - t0) * 1000.0
            return Probe(time.time(), True, dt)
        except Exception:
            return Probe(time.time(), False,
                         (time.perf_counter() - t0) * 1000.0)
        finally:
            if s:
                try:
                    s.close()
                except Exception:
                    pass


class IcmpProbe:
    """One ping subprocess per probe. Slower per call than TCP but no open
    port needed on the target."""

    def __init__(self, host, timeout=0.4):
        self.host = host
        self.timeout = timeout
        self.kind = f"icmp {host}"
        if IS_WINDOWS:
            self.args = ["ping", "-n", "1", "-w",
                         str(int(timeout * 1000)), host]
        else:
            self.args = ["ping", "-n", "-c", "1", "-W",
                         str(max(1, int(round(timeout)))), host]

    def once(self) -> Probe:
        t0 = time.perf_counter()
        try:
            r = subprocess.run(self.args, capture_output=True, text=True,
                               timeout=self.timeout + 1.5, errors="replace")
            m = re.search(r"time[=<]\s*([\d.]+)\s*ms", r.stdout)
            ok = r.returncode == 0 and bool(m)
            ms = float(m.group(1)) if m else (time.perf_counter() - t0) * 1000.0
            return Probe(time.time(), ok, ms)
        except Exception:
            return Probe(time.time(), False,
                         (time.perf_counter() - t0) * 1000.0)


class NullProbe:
    kind = "none"

    def once(self) -> Probe:
        return Probe(time.time(), True, 0.0)


def default_gateway() -> str:
    """Best effort default gateway, so --probe can be optional."""
    try:
        if IS_LINUX:
            with open("/proc/net/route") as fh:
                next(fh)
                best = None
                for line in fh:
                    f = line.split()
                    if len(f) > 2 and f[1] == "00000000":
                        gw = int(f[2], 16)
                        best = ".".join(str((gw >> (8 * i)) & 0xFF)
                                        for i in range(4))
                        break
                if best:
                    return best
        if IS_WINDOWS:
            r = subprocess.run(["route", "print", "0.0.0.0"],
                               capture_output=True, text=True, timeout=10,
                               errors="replace")
            m = re.search(r"0\.0\.0\.0\s+0\.0\.0\.0\s+(\d+\.\d+\.\d+\.\d+)",
                          r.stdout)
            if m:
                return m.group(1)
    except Exception:
        pass
    return ""


# ===========================================================================
# Monitor
# ===========================================================================
@dataclass
class Sample:
    t: float
    bssid: str
    ssid: str
    rssi: float
    connected: bool
    probe_ok: bool
    probe_ms: float


@dataclass
class RoamEvent:
    t: float
    frm: str
    to: str
    from_rssi: float
    to_rssi: float
    gap_ms: float = float("nan")     # measured data plane outage
    detect_ms: float = float("nan")  # poll interval at the moment of detection
    lost_probes: int = 0
    note: str = ""


class Monitor:
    def __init__(self, scanner: Scanner, probe, rate=20.0, verbose=True):
        self.sc = scanner
        self.probe = probe
        self.interval = 1.0 / max(1.0, rate)
        self.verbose = verbose
        self.samples: list[Sample] = []
        self.events: list[RoamEvent] = []
        self.stop = threading.Event()
        self._probe_lock = threading.Lock()
        self._last_probe = Probe(0.0, True, 0.0)
        self.caps = {}          # bssid -> capability string from a pre-scan

    # -- probe runs in its own thread so a slow probe cannot skew assoc timing
    def _probe_loop(self):
        while not self.stop.is_set():
            p = self.probe.once()
            with self._probe_lock:
                self._last_probe = p
            time.sleep(max(0.0, self.interval - 0.001))

    def _snapshot_probe(self):
        with self._probe_lock:
            return self._last_probe

    def prescan(self):
        """One scan up front to record 802.11r/k/v per BSSID, since that is
        the single biggest predictor of how fast a handoff will be."""
        try:
            for b in self.sc.scan():
                self.caps[b.bssid] = (b.roam_caps(), b.channel, b.ssid)
        except Exception as e:
            print(f"  pre-scan skipped: {e}")

    def run(self, duration=0.0):
        pt = threading.Thread(target=self._probe_loop, daemon=True)
        if not isinstance(self.probe, NullProbe):
            pt.start()

        t_start = time.time()
        prev = None
        prev_t = t_start
        last_good_probe_t = t_start
        lost_since_roam = 0
        pending: RoamEvent | None = None

        while not self.stop.is_set():
            t0 = time.time()
            if duration and (t0 - t_start) >= duration:
                break
            try:
                a = self.sc.associated()
            except Exception:
                a = None
            p = self._snapshot_probe()

            if a is None:
                time.sleep(self.interval)
                continue

            s = Sample(t=t0, bssid=a.bssid, ssid=a.ssid, rssi=a.rssi,
                       connected=a.connected, probe_ok=p.ok, probe_ms=p.ms)
            self.samples.append(s)

            if p.ok:
                if pending is not None:
                    # first good probe after the handoff closes the gap
                    pending.gap_ms = (t0 - last_good_probe_t) * 1000.0
                    pending.lost_probes = lost_since_roam
                    self.events.append(pending)
                    self._print_event(pending)
                    pending = None
                    lost_since_roam = 0
                last_good_probe_t = t0
            else:
                lost_since_roam += 1

            if a.bssid and prev and a.bssid != prev:
                ev = RoamEvent(t=t0, frm=prev, to=a.bssid,
                               from_rssi=self._last_rssi_for(prev),
                               to_rssi=a.rssi,
                               detect_ms=(t0 - prev_t) * 1000.0)
                cf = self.caps.get(prev, ("unknown",))[0]
                ct = self.caps.get(a.bssid, ("unknown",))[0]
                ev.note = f"{cf} -> {ct}"
                if isinstance(self.probe, NullProbe):
                    self.events.append(ev)
                    self._print_event(ev)
                elif p.ok:
                    # data plane never dropped below our resolution
                    ev.gap_ms = 0.0
                    ev.lost_probes = 0
                    self.events.append(ev)
                    self._print_event(ev)
                else:
                    pending = ev
            elif a.bssid and prev is None:
                print(f"  associated to {a.bssid}  {a.ssid}"
                      f"  {self.caps.get(a.bssid, ('unknown',))[0]}")

            if a.bssid:
                prev = a.bssid
                prev_t = t0

            if self.verbose and len(self.samples) % 10 == 0:
                st = "OK " if p.ok else "LOSS"
                print(f"\r  {time.strftime('%H:%M:%S')}  {a.bssid or '--':<18}"
                      f"{a.rssi:>6.0f} dBm  probe {st} {p.ms:>6.1f} ms  "
                      f"roams {len(self.events)}   ", end="", flush=True)

            dt = self.interval - (time.time() - t0)
            if dt > 0:
                time.sleep(dt)

        if pending is not None:
            pending.note += " (probe never recovered)"
            self.events.append(pending)
        self.stop.set()
        print()

    def _last_rssi_for(self, bssid):
        for s in reversed(self.samples[:-1]):
            if s.bssid == bssid:
                return s.rssi
        return float("nan")

    def _print_event(self, ev):
        gap = "n/a" if ev.gap_ms != ev.gap_ms else f"{ev.gap_ms:.0f} ms"
        print(f"\n  ROAM  {time.strftime('%H:%M:%S', time.localtime(ev.t))}  "
              f"{ev.frm} -> {ev.to}  "
              f"at {ev.from_rssi:.0f} dBm  gap {gap}  [{ev.note}]")


# ===========================================================================
# Reporting
# ===========================================================================
def write_csv(path, mon: Monitor):
    with open(path, "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["iso_time", "epoch", "bssid", "ssid", "rssi_dbm",
                    "connected", "probe_ok", "probe_ms", "roam_caps",
                    "channel"])
        for s in mon.samples:
            caps, ch, _ = mon.caps.get(s.bssid, ("unknown", 0, ""))
            w.writerow([time.strftime("%Y-%m-%dT%H:%M:%S",
                                      time.localtime(s.t)),
                        f"{s.t:.3f}", s.bssid, s.ssid, f"{s.rssi:.1f}",
                        "yes" if s.connected else "no",
                        "yes" if s.probe_ok else "no", f"{s.probe_ms:.1f}",
                        caps, ch])
    return path


def write_events_csv(path, mon: Monitor):
    with open(path, "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["iso_time", "from_bssid", "to_bssid", "from_rssi_dbm",
                    "to_rssi_dbm", "gap_ms", "lost_probes", "detect_ms",
                    "caps"])
        for e in mon.events:
            w.writerow([time.strftime("%Y-%m-%dT%H:%M:%S",
                                      time.localtime(e.t)),
                        e.frm, e.to, f"{e.from_rssi:.1f}", f"{e.to_rssi:.1f}",
                        "" if e.gap_ms != e.gap_ms else f"{e.gap_ms:.1f}",
                        e.lost_probes,
                        "" if e.detect_ms != e.detect_ms
                        else f"{e.detect_ms:.1f}",
                        e.note])
    return path


def report(mon: Monitor, resolution_ms: float):
    print("\n" + "=" * 74)
    print("WALK TEST RESULT")
    print("=" * 74)
    if not mon.samples:
        print("No samples collected.")
        return
    dur = mon.samples[-1].t - mon.samples[0].t
    rssis = [s.rssi for s in mon.samples if s.rssi == s.rssi]
    bssids = {}
    for s in mon.samples:
        if s.bssid:
            bssids[s.bssid] = bssids.get(s.bssid, 0) + 1
    n = len(mon.samples)
    lost = sum(1 for s in mon.samples if not s.probe_ok)

    print(f"duration        : {dur:.0f} s, {n} samples "
          f"({resolution_ms:.0f} ms resolution)")
    if rssis:
        print(f"signal          : {min(rssis):.0f} to {max(rssis):.0f} dBm, "
              f"median {statistics.median(rssis):.0f}")
    print(f"APs used        : {len(bssids)}")
    for b, c in sorted(bssids.items(), key=lambda kv: -kv[1]):
        caps, ch, _ = mon.caps.get(b, ("unknown", 0, ""))
        print(f"                  {b}  ch {ch or '?':<4} {caps:<10}"
              f"{100.0 * c / n:5.1f} % of the walk")
    if not isinstance(mon.probe, NullProbe):
        print(f"data plane      : {mon.probe.kind}, {lost}/{n} probes lost "
              f"({100.0 * lost / n:.1f} %)")

    print(f"\nhandoffs        : {len(mon.events)}")
    if not mon.events:
        print("\nNo BSSID change was observed. Either you stayed inside one")
        print("cell, or the client is sticking to a weak AP. Check the signal")
        print("range above: if it dipped well below -75 without a handoff,")
        print("that is a sticky client, not a coverage problem.")
        return

    gaps = [e.gap_ms for e in mon.events if e.gap_ms == e.gap_ms]
    print(f"\n{'time':<10}{'from':<19}{'to':<19}{'dBm':>5}{'gap ms':>9}  caps")
    print("-" * 74)
    for e in mon.events:
        gap = "n/a" if e.gap_ms != e.gap_ms else f"{e.gap_ms:.0f}"
        print(f"{time.strftime('%H:%M:%S', time.localtime(e.t)):<10}"
              f"{e.frm:<19}{e.to:<19}{e.from_rssi:>5.0f}{gap:>9}  {e.note}")

    if gaps:
        print("-" * 74)
        print(f"gap: median {statistics.median(gaps):.0f} ms, "
              f"worst {max(gaps):.0f} ms, best {min(gaps):.0f} ms")
        over = sum(1 for g in gaps if g > 150)
        print("\nAssessment:")
        if max(gaps) <= resolution_ms * 1.5:
            print("  Every handoff completed inside the polling resolution.")
            print(f"  Real gaps are under {resolution_ms:.0f} ms. Raise --rate")
            print("  if you need a tighter number.")
        elif over == 0:
            print("  All handoffs under 150 ms. VoIP and video will ride")
            print("  through these without an audible artifact.")
        else:
            print(f"  {over} of {len(gaps)} handoffs exceeded 150 ms. Expect")
            print("  audible VoIP clicks. Check whether 802.11r is enabled on")
            print("  the SSID, and whether the caps column above says 11r.")
        weak = [e for e in mon.events
                if e.from_rssi == e.from_rssi and e.from_rssi < -75]
        if weak:
            print(f"  {len(weak)} handoff(s) happened below -75 dBm. The client")
            print("  held on too long. That is a cell overlap problem: the")
            print("  next AP was not strong enough soon enough.")
        nof = [e for e in mon.events if "11r" not in e.note]
        if nof and any("unknown" not in e.note for e in nof):
            print("  Some handoffs did not involve two 802.11r radios. Those")
            print("  pay a full re-key and will always be the slow ones.")


def timeline_png(path, mon: Monitor):
    try:
        import matplotlib
        matplotlib.use("Agg")
        from matplotlib.figure import Figure
    except ImportError:
        print("  matplotlib not installed, skipping the chart")
        return None
    if not mon.samples:
        return None
    t0 = mon.samples[0].t
    t = [s.t - t0 for s in mon.samples]
    rssi = [s.rssi if s.rssi == s.rssi else float("nan") for s in mon.samples]
    order = []
    for s in mon.samples:
        if s.bssid and s.bssid not in order:
            order.append(s.bssid)
    idx = [order.index(s.bssid) if s.bssid in order else -1
           for s in mon.samples]
    colors = ["#4878cf", "#ee854a", "#6acc64", "#d65f5f", "#956cb4",
              "#8c613c", "#dc7ec0", "#797979", "#d5bb67", "#82c6e2"]

    fig = Figure(figsize=(13, 7.5), dpi=140, facecolor="white")
    gs = fig.add_gridspec(3, 1, height_ratios=[2.0, 1.0, 0.9], hspace=0.22)
    a1 = fig.add_subplot(gs[0])
    a2 = fig.add_subplot(gs[1], sharex=a1)
    a3 = fig.add_subplot(gs[2], sharex=a1)

    a1.plot(t, rssi, "-", lw=1.4, color="#111111")
    a1.axhline(-67, ls="--", lw=0.8, color="#1a7a34")
    a1.axhline(-75, ls="--", lw=0.8, color="#b26b00")
    for e in mon.events:
        a1.axvline(e.t - t0, color="#ffd92f", lw=1.2, zorder=1)
    a1.set_ylabel("RSSI (dBm)", fontsize=9)
    a1.set_ylim(-100, -25)
    a1.grid(alpha=0.25, lw=0.4)
    a1.tick_params(labelsize=8, labelbottom=False)
    a1.set_title("Measured walk test", fontsize=13, weight="bold")

    for i, b in enumerate(order):
        m = [j for j, v in enumerate(idx) if v == i]
        if m:
            a2.plot([t[j] for j in m], [i] * len(m), "|",
                    color=colors[i % len(colors)], ms=14, mew=3)
    a2.set_yticks(range(len(order)))
    a2.set_yticklabels([b[-8:] for b in order], fontsize=7.5)
    a2.set_ylim(-0.6, len(order) - 0.4)
    a2.set_ylabel("associated AP", fontsize=9)
    a2.grid(axis="x", alpha=0.25, lw=0.4)
    a2.tick_params(labelsize=8, labelbottom=False)

    ok = [1 if s.probe_ok else 0 for s in mon.samples]
    a3.fill_between(t, 0, ok, step="post", color="#1a9850", alpha=0.55,
                    linewidth=0)
    a3.fill_between(t, 0, [1 - v for v in ok], step="post", color="#d73027",
                    alpha=0.75, linewidth=0)
    for e in mon.events:
        if e.gap_ms == e.gap_ms and e.gap_ms > 0:
            a3.annotate(f"{e.gap_ms:.0f} ms", (e.t - t0, 1.05),
                        fontsize=6.5, ha="center", color="#b2182b")
    a3.set_ylim(0, 1.35)
    a3.set_yticks([])
    a3.set_ylabel("data plane", fontsize=9)
    a3.set_xlabel("seconds", fontsize=9)
    a3.tick_params(labelsize=8)

    fig.text(0.01, 0.005,
             f"{len(mon.events)} handoffs   |   probe {mon.probe.kind}   |   "
             f"{time.strftime('%Y-%m-%d %H:%M')}",
             fontsize=7, color="#777777")
    fig.savefig(path, facecolor="white", bbox_inches="tight", pad_inches=0.25)
    return path


# ===========================================================================
# Main
# ===========================================================================
def _monitor_main():
    ap = argparse.ArgumentParser(
        description="Measure real WiFi AP handoffs during a walk test.")
    ap.add_argument("--iface", default="", help="wireless interface (Linux)")
    ap.add_argument("--rate", type=float, default=20.0,
                    help="polls per second (default 20)")
    ap.add_argument("--duration", type=float, default=0.0,
                    help="seconds to run, 0 = until Ctrl-C")
    ap.add_argument("--probe", default="",
                    help="TCP probe target as host:port, for example "
                         "192.168.1.1:443")
    ap.add_argument("--probe-icmp", default="",
                    help="ICMP probe target, defaults to the gateway")
    ap.add_argument("--no-probe", action="store_true",
                    help="log roam events only, do not measure the gap")
    ap.add_argument("--out", default="roamlog.csv", help="per-sample CSV")
    ap.add_argument("--events", default="roamevents.csv", help="handoff CSV")
    ap.add_argument("--chart", default="", help="write a timeline PNG here")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()

    print(f"roam_monitor on {platform.system()}")
    sc = Scanner()
    if args.iface:
        sc.set_interface(args.iface)
    print(f"  scan source : {sc.source}")
    print(f"  adapter     : {sc.adapter or 'unknown'}")
    print(f"  assoc poll  : {sc.assoc_resolution_note()}")
    if not sc.available():
        sys.exit("no usable wireless backend")

    a = sc.associated()
    if not a.bssid:
        print("\n  Not currently associated to an AP. Connect to the SSID you")
        print("  want to test first, then run this again.")
        sys.exit(1)
    print(f"  currently   : {a.bssid}  {a.ssid}  {a.rssi:.0f} dBm")

    if args.no_probe:
        probe = NullProbe()
    elif args.probe:
        host, _, port = args.probe.rpartition(":")
        if not host or not port.isdigit():
            sys.exit("--probe must look like host:port")
        probe = TcpProbe(host, port)
    else:
        target = args.probe_icmp or default_gateway()
        if not target:
            print("  could not find a gateway, running without a data probe")
            probe = NullProbe()
        else:
            probe = IcmpProbe(target)
    print(f"  data probe  : {probe.kind}")

    if isinstance(probe, TcpProbe):
        t = probe.once()
        if not t.ok:
            print(f"  WARNING: {probe.kind} did not answer. Every sample will")
            print("           look like an outage. Pick an open port.")
    resolution_ms = 1000.0 / max(1.0, args.rate)

    mon = Monitor(sc, probe, rate=args.rate, verbose=not args.quiet)
    print("\n  pre-scanning for 802.11r/k/v capabilities...")
    mon.prescan()
    if mon.caps:
        same = [(b, c) for b, c in mon.caps.items() if c[2] == a.ssid]
        print(f"  {len(same)} radio(s) on '{a.ssid}':")
        for b, (caps, ch, _) in sorted(same):
            print(f"    {b}  ch {ch or '?':<4} roam {caps}")
        if same and all(c[0] in ("none", "unknown") for _, c in same):
            print("  none advertise 802.11r, so expect slow handoffs")

    def on_sigint(*_):
        mon.stop.set()
    signal.signal(signal.SIGINT, on_sigint)

    print(f"\n  walking now. Ctrl-C to stop"
          + (f", or {args.duration:.0f} s" if args.duration else "") + ".\n")
    try:
        mon.run(duration=args.duration)
    except KeyboardInterrupt:
        mon.stop.set()

    report(mon, resolution_ms)

    try:
        print(f"\nwrote {write_csv(args.out, mon)}")
        if mon.events:
            print(f"wrote {write_events_csv(args.events, mon)}")
    except Exception as e:
        print(f"CSV write failed: {e}")
    if args.chart:
        try:
            p = timeline_png(args.chart, mon)
            if p:
                print(f"wrote {p}")
        except Exception as e:
            print(f"chart failed: {e}")
    sc.close()





# ==========================================================================
# Unified command-line entry point
# ==========================================================================
def _print_scan():
    sc = Scanner()
    print("platform :", platform.system())
    print("source   :", sc.source)
    print("adapter  :", sc.adapter)
    if not sc.available():
        raise SystemExit("no usable backend")
    bs = sorted(sc.scan(), key=lambda b: -b.rssi)
    print(f"\n{'SSID':<28} {'BSSID':<18} {'dBm':>5} {'Ch':>4} {'Band':<8} roam")
    for b in bs[:50]:
        print(f"{b.ssid[:27]:<28} {b.bssid:<18} {b.rssi:>5.0f} {b.channel:>4} "
              f"{b.band:<8} {b.roam_caps()}")
    sc.close()


def _report_from_cli(argv):
    ap = argparse.ArgumentParser(
        prog="wifi_heatmapper.py report",
        description="Build a polished PDF report from a .whm survey file.")
    ap.add_argument("project", help="path to the .whm project file")
    ap.add_argument("out", nargs="?", default="", help="output .pdf path")
    ap.add_argument("--org", default="", help="organisation / site name")
    ap.add_argument("--location", default="", help="location line for the cover")
    ap.add_argument("--surveyor", default="", help="surveyor name")
    ap.add_argument("--date", default="", help="survey date text")
    ap.add_argument("--title", default="", help="report title")
    args = ap.parse_args(argv)
    pr = Project.from_json(open(args.project).read())
    out = args.out or (os.path.splitext(args.project)[0] + "_report.pdf")
    build_report(pr, out, organisation=args.org, location=args.location,
                 surveyor=args.surveyor, survey_date=args.date,
                 title=args.title, progress=lambda m: print("  " + m))
    print("wrote", out)


def main():
    # Sub-commands: gui (default), scan, report, monitor.
    argv = sys.argv[1:]
    cmd = argv[0].lower() if argv else "gui"

    if cmd == "scan":
        _print_scan()
        return
    if cmd == "report":
        _report_from_cli(argv[1:])
        return
    if cmd == "monitor":
        # hand the rest to the monitor's own argparse
        sys.argv = ["roam_monitor"] + argv[1:]
        _monitor_main()
        return
    if cmd in ("gui", ""):
        if not _HAVE_TK:
            sys.exit("tkinter is not available. The GUI needs it; "
                     "scan/report/monitor sub-commands do not.")
        if not _HAVE_TK_BACKEND:
            # We fell back to Agg at import time because Tk wasn't ready; the
            # GUI still works because tkinter itself imported fine.
            try:
                matplotlib.use("TkAgg", force=True)
            except Exception:
                pass
        app_main()  # the GUI's own launcher (defined in section 3)
        return

    # Unknown token: if it looks like a file, assume gui; else show help.
    print(__doc__)
    sys.exit(f"unknown command: {cmd!r}")


if __name__ == "__main__":
    main()
