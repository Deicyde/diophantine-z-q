#!/usr/bin/env python3
"""PAR10 generator (kit rule 19): hard-coded file list, new files only, mechanical, byte-reproducible.

Reads exactly the three named PA source files under the repo root given as argv[1], writes the three
named PAR10 targets (refusing to overwrite) and pristine copies under argv[2], and prints sha256 sums.
"""
import hashlib
import os
import re
import sys

ROOT = sys.argv[1]
PRISTINE = sys.argv[2]
CONE = "ZInQKernel/Contrib/OneProof/Ms7Mx/S8/Cone/"
MODP = "ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone."

SOURCES = [
    (CONE + "Ms7Mx_G6_C_Ms7Mx_G5_C_Ms7Mx_MQ_RepPostGPA.lean",
     CONE + "Ms7Mx_G6_C_Ms7Mx_G5_C_Ms7Mx_MQ_RepPostGPAR10.lean",
     [MODP + "Ms7Mx_G6_C_Ms7Mx_G5_C_Ms7Mx_MQ_RepPostGPA",
      "ZInQKernel.Contrib.OneProof.Ms7Mx.S8.BaseZeroItem4"],
     ("/-- **The post leaves `PostLeavesMS75MFNBNCGS8PA` from the new ones**", "end PostP")),
    (CONE + "Ms78Final_LeavesN6RFGPA.lean",
     CONE + "Ms78Final_LeavesN6RFGPAR10.lean",
     [MODP + "Ms78Final_LeavesN6RFGPA",
      MODP + "Ms7Mx_G6_C_Ms7Mx_G5_C_Ms7Mx_MQ_RepPostGPAR10"],
     ("/-- **The leaves with `mglR` filled**", "end ZInQ.Contrib.OneProof.Ms78Final")),
    (CONE + "Ms78Final_FitN6EREFRUGPA.lean",
     CONE + "Ms78Final_FitN6EREFRUGPAR10.lean",
     [MODP + "Ms78Final_FitN6EREFRUGPA",
      MODP + "Ms78Final_LeavesN6RFGPAR10"],
     None),
]

RENAMES = [
    ("PostLeavesMS75MFPNBNCGS8PA", "PostLeavesMS75MFPNBNCGS8PAR10"),
    ("RCLeavesMS78N6RFGS8PA", "RCLeavesMS78N6RFGS8PAR10"),
    ("restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PA",
     "restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PAR10"),
]


def module_of(path):
    return path[:-len(".lean")].replace("/", ".")


def generate(src, dst, extra, cut):
    with open(os.path.join(ROOT, src), encoding="utf-8") as f:
        text = f.read()
    lines = text.split("\n")
    # extra imports after the last import line
    last_imp = max(i for i, l in enumerate(lines) if l.startswith("import "))
    lines[last_imp + 1:last_imp + 1] = ["import " + m for m in extra]
    text = "\n".join(lines)
    # header docstring
    start = text.index("/-! ")
    end = text.index("-/", start) + 2
    header = ("/-! PAR10 copy of `" + module_of(src) + "` (generated): its declarations with the members\n"
              "named below renamed with the suffix `PAR10`, the rep-free leaves over the PA edition. -/")
    text = text[:start] + header + text[end:]
    # truncation
    if cut is not None:
        a = text.index(cut[0])
        assert text.count(cut[0]) == 1, cut[0]
        b = text.index("\n" + cut[1], a) + 1
        text = text[:a] + text[b:]
    # renames on identifier boundaries
    for old, new in RENAMES:
        text = re.sub(r"(?<![A-Za-z0-9_'])" + re.escape(old) + r"(?![A-Za-z0-9_'])", new, text)
    return text


for src, dst, extra, cut in SOURCES:
    out = generate(src, dst, extra, cut)
    target = os.path.join(ROOT, dst)
    assert not os.path.exists(target), "refusing to overwrite " + dst
    with open(target, "w", encoding="utf-8") as f:
        f.write(out)
    pristine = os.path.join(PRISTINE, dst)
    os.makedirs(os.path.dirname(pristine), exist_ok=True)
    with open(pristine, "w", encoding="utf-8") as f:
        f.write(out)
    print(hashlib.sha256(out.encode("utf-8")).hexdigest() + "  " + dst)
