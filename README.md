# WiFi Heat Mapper

A desktop tool for WiFi site surveys. Load a floor plan, walk the building
tagging your location, and it measures real signal strength (dBm) from every
access point at each spot. It then produces coverage heat maps, roaming/handoff
analysis, and a polished PDF report.

Runs on Windows and Linux. Ships as a single Python file.

## Features

- **Coverage heat maps** per SSID, from measured dBm (not estimates)
- **Roaming analysis** — handoff readiness, second-best-AP coverage, AP zones,
  and cell-edge crossover stats, split per band (5 GHz / 2.4 GHz)
- **802.11r/k/v detection** read straight from the beacons
- **Walk simulation** — trace a route and model how a client would hand off
- **Live walk test** (`monitor`) that measures *real* handoff times, not just
  predictions
- **Polished PDF report** — cover, executive summary, per-network maps, and a
  methodology note, suitable for handing to non-technical stakeholders
- **CSV + PNG export** of raw readings and any view

## Requirements

```
pip install numpy matplotlib pillow
```

`tkinter` is also needed for the GUI. It ships with the standard python.org
Windows/macOS installer. On Linux: `sudo apt install python3-tk`.

## Usage

Drop `wifi_heatmapper.py` anywhere and run it. No other files needed.

```
python wifi_heatmapper.py              # launch the GUI (default)
python wifi_heatmapper.py scan         # print a one-shot scan table
python wifi_heatmapper.py report IN.whm OUT.pdf [--org NAME --surveyor NAME]
python wifi_heatmapper.py monitor --help   # live roaming walk-test
```

### Basic workflow

1. Launch the GUI and load a floor plan image.
2. Set the scale (click two points a known distance apart).
3. Walk the building. At each spot, stand still and capture a reading; it drops
   a point on the map.
4. Switch to the Heat map and Roaming tabs to review coverage and handoff.
5. Export a **Full report** (designed PDF) or **Raw report** (plain data dump)
   from the Export tab.

## How the signal is measured

Accuracy depends on the platform backend:

| Platform | Backend | Signal | 802.11r/k/v |
|---|---|---|---|
| Windows | WlanAPI (`wlanapi.dll`) | measured dBm | yes |
| Windows | `netsh` fallback | estimated | no |
| Linux | `iw scan` | measured dBm | yes |
| Linux | `nmcli` fallback | estimated | no |

Run natively for best results. **WSL2 cannot see the internal WiFi card** (the
VM only gets a virtual NIC), so run on Windows directly there.

## Notes on accuracy

- Coverage and 802.11r / co-channel findings are **measured** and
  high-confidence.
- Handoff-readiness percentages are **modeled estimates** from interpolated
  signal plus a generic client roaming profile (Aggressive / Typical / Sticky).
  Good for spotting design problems; not a guaranteed number.
- For hard, measured handoff times, use the `monitor` walk test.

## File format

Surveys are saved as `.whm` (JSON with the embedded floor plan and all
per-radio readings), so a project is fully reproducible from one file.

## License

MIT
