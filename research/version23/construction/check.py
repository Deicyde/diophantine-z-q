"""Version 23 finite checks. Run from the repository root with Python 3.12."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import arithmetic
import bindings
import endpoint
import reference
import tables
from direct import require
from tables import ROOT, SOURCE, digest, read_json


def retained(tex):
    """Compare every unchanged byte, with explicit line ranges for the changes."""
    path = HERE.parent/"RETAINED-EDITS.json"
    record = read_json(path.read_bytes())
    old = ROOT/"manuscripts/quartic_v22.tex"
    require(record["base"] == old.relative_to(ROOT).as_posix() and
            record["target"] == SOURCE.relative_to(ROOT).as_posix(), "edit paths")
    before = old.read_bytes()
    require(digest(before) == record["base_sha256"] ==
            "15576881d6ff053ebac0a064820486d3878b67a809837defe18e85dcbc3d7193",
            "Version 22 source")
    require(digest(tex) == record["target_sha256"], "Version 23 source")
    a, b = before.splitlines(True), tex.splitlines(True)
    i = j = kept = 0
    for patch in record["edits"]:
        l, r = patch["v22_lines"]
        u, v = patch["v23_lines"]
        require(i <= l-1 <= r <= len(a) and j <= u-1 <= v <= len(b), "line ranges")
        require(a[i:l-1] == b[j:u-1], "unexpected change before "+str(l))
        require(digest(b"".join(a[l-1:r])) == patch["old_sha256"] and
                digest(b"".join(b[u-1:v])) == patch["new_sha256"], patch["reason"])
        kept += l-1-i
        i, j = r, v
    require(a[i:] == b[j:], "unexpected tail change")
    require([t["v22_lines"] for t in record["edits"]] ==
            [[42,42], [44,44], [60,60], [75,83], [90,89], [102,105], [182,182],
             [212,219], [234,235], [250,251], [464,466], [614,614], [669,685],
             [693,695], [703,706], [728,737], [1902,1906], [57374,57374]],
            "unexpected retained edits")
    return dict(base_sha256=digest(before), ledger_sha256=digest(path.read_bytes()),
                retained_lines=kept+len(a)-i, changes=len(record["edits"]))


def printed_claims(tex, census):
    end = tex.split(r"\label{v23:conclusion}", 1)[1].split(r"\clearpage", 1)[0]
    largest = end.split(r"\begin{gathered}", 1)[1].split(r"\end{gathered}", 1)[0]
    decimal = re.sub(r"\\\\|\s", "", largest)
    poly = tables.expand(tables.printed_rows(tex))
    require(poly[(56, 57, 96, 97)] == int(decimal) and
            decimal == census["largest_absolute_coefficient"], "largest coefficient")
    required = (r"P_{138}(x_1,\ldots,x_{138})=\sum_{i=1}^{116}\mathcal U_i^2",
                r"\exists x_2,\ldots,x_{138}\in\Q", r"2\,252", "413 bits",
                r"53\,652", "745 terms", r"x_{56}x_{57}x_{96}x_{97}")
    require(all(t in end for t in required) and census["row_terms"] == 745, "theorem")
    abstract = tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    require(all(t in abstract for t in ("138 variables", r"2\,252", r"2^{413}", r"53\,652")),
            "abstract census")


def controls(tex, rows):
    """Each corrupted display must be rejected by the row checker itself."""
    count = 0
    for before, after in [(r"x_{1}^2-x_{9}", r"x_{1}^2-x_{8}"),
                          (r"\tag{Q116}", r"\tag{Q117}"),
                          ("% V23_ROW 1 inputSquare", "% V23_ROW 1 changed"),
                          (r"\varpi=193", r"\varpi=191"),
                          (r"\varpi^{7}", r"\varpi^{1}"),
                          (r"\varpi^{27}", r"\varpi^{26}"),
                          (r"x_{138}", r"x_{139}")]:
        marker = r"\label{v23:table}"
        prefix, table = tex.split(marker)
        require(before in table.split(r"\endgroup", 1)[0], "missing control target "+before)
        altered = prefix+marker+table.replace(before, after, 1)
        try:
            tables.compare(tables.printed_rows(altered), rows, "deliberate corruption")
        except ValueError:
            count += 1
        else:
            raise ValueError("undetected mutation of "+before)
    return count


def replay():
    old = ROOT/"research/version22/construction/check.py"
    env = {k: v for k, v in os.environ.items() if not
           re.search(r"TOKEN|SECRET|PASSWORD|API_KEY|^(GH_|GITHUB_|ANTHROPIC_|OPENAI_|PYTHON)", k, re.I)}
    env["PYTHONUTF8"] = "1"
    result = subprocess.run([sys.executable, "-B", "-X", "utf8", str(old)], check=True,
                            cwd=ROOT, env=env, stdout=subprocess.PIPE)
    return result.stdout.decode("utf8").strip()


def generate_report():
    require(__debug__, "retained checks need assertions")
    data = SOURCE.read_bytes()
    tex = data.decode("utf-8")
    changes = retained(data)
    census = tables.verify(tex)
    printed_claims(tex, census)
    rows = tables.printed_rows(tex)
    report = dict(schema="version23-construction-check/v1",
                  scope="Exact finite identities and regression cases. Arithmetic proof and "
                        "source correspondence require separate review.",
                  source=SOURCE.relative_to(ROOT).as_posix(), source_sha256=digest(data),
                  retained=changes, census=census, reference=reference.verify(rows, tex),
                  arithmetic=arithmetic.verify(tex), endpoint=endpoint.verify(),
                  corruptions_rejected=controls(tex, rows), previous_check=replay())
    output = (json.dumps(report, indent=2, sort_keys=True)+"\n").encode("ascii")
    return data, report, output


def main():
    data, report, output = generate_report()
    bindings.verify(data, output)
    out = ROOT/"build/version23/construction.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(output)
    print("All seven application comparisons match their TeX passages and evidence.")
    print(report["previous_check"])
    print(json.dumps(report['census'], sort_keys=True))
    print(f"Version 23 finite checks passed. {report['corruptions_rejected']} row mutations and "
          f"{report['arithmetic']['product_corruptions_rejected']} product mutations rejected.")
    print(f"{out.relative_to(ROOT).as_posix()} SHA-256 {digest(out.read_bytes())}")


if __name__ == "__main__":
    main()
