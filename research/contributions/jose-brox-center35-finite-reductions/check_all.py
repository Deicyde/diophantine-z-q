"""Compare exact reduction and depth data with the committed receipts."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
for checker, receipt in (("check_reductions.py", "receipt.txt"),
                         ("check_depths.py", "depth-receipt.txt")):
    run = subprocess.run(
        [sys.executable, "-I", "-S", "-B", str(here / checker)],
        cwd=here, check=True, stdout=subprocess.PIPE,
    )
    if run.stdout != (here / receipt).read_bytes():
        raise SystemExit(f"{checker} output does not match {receipt}")
    print(f"{receipt} verified")
