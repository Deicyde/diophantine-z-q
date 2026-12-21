"""Check the exact committed compact35 receipt."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
result = subprocess.run(
    [sys.executable, "-I", "-S", "-B", str(here / "check_compact35.py")],
    cwd=here, check=True, stdout=subprocess.PIPE,
)
if result.stdout != (here / "receipt.json").read_bytes():
    print(result.stdout.decode("utf-8"), end="")
    raise SystemExit("compact35 replay did not match receipt.json")
print("compact35 receipt verified")
