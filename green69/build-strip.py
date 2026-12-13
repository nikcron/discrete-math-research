"""Rebuild the accompanying mathematical note with the configured attribution."""
import os
from pathlib import Path
import typst

root = Path(__file__).parent
agent, model = (os.environ[key] for key in ("OMA_AGENT", "OMA_MODEL"))
if not (agent and model):
    raise SystemExit("Missing configured attribution")
typst.compile(str(root / "Strip-averages.typ"), output=str(root / "Strip-averages.pdf"),
              sys_inputs={"agent": agent, "model": model})
