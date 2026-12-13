"""Rebuild the accompanying mathematical note with the configured attribution."""
import os
from pathlib import Path
import typst

root = Path(__file__).parent
agent, model = (os.environ[key] for key in ("OMA_AGENT", "OMA_MODEL"))
if not (agent and model):
    raise SystemExit("Missing configured attribution")
typst.compile(str(root / "Meromorphic-primitives.typ"), output=str(root / "Meromorphic-primitives.pdf"),
              sys_inputs={"agent": agent, "model": model})
