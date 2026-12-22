"""Authenticate the merged member and independently read its printed table."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import json
import re

from direct import coordinate_order, direct_rows, require


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
UPSTREAM = "research/contributions/brox_explicit138_20261207"
DIR = UPSTREAM + "/computation/three_label_specified138_linear_20261207"
SOURCE = ROOT / "manuscripts/quartic_v23.tex"
REFERENCE = ROOT / "research/version22/construction/inputs/quadrics.json"
PINS = {
    "quadrics.json": (DIR + "/system.json",
                      "63e1a9705add3f4eebfe211acfe67a5e11657f438d32a346883ca84a790675ce"),
    "expanded138.txt": (DIR + "/expanded-specified.txt",
                        "45de8d89a265b7a35f764b4333e5e0c8fb874e421077f648d5191cbf7a8b9192"),
    "polynomial.json": (UPSTREAM + "/polynomial.json",
                        "ad7c0b8464d7f0aaf3c209b5761270fc258219f7404eeb2e05a41656f6c75614"),
}


def digest(data):
    return sha256(data).hexdigest()


def no_duplicates(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate JSON key")
    return result


def read_json(data):
    return json.loads(data, object_pairs_hook=no_duplicates)


def inputs():
    manifest = read_json((HERE/"INPUTS.json").read_bytes())
    require(manifest["note_merge"] == "c0cfcbc7ec7c1a81d63c768e5e4e99a7aef82d98", "note merge")
    require(manifest["note_head"] == "22803bb963c4a97e3b8d4b946b49d9ff781d44f8", "note head")
    result = {}
    for item in manifest["files"]:
        name = Path(item["path"]).name
        require(name in PINS and name not in result, "unrecognized or duplicate input")
        origin, pin = PINS[name]
        path = HERE/"inputs"/name
        require(item["path"] == path.relative_to(ROOT).as_posix(), "input pathname")
        require(item["from_path"] == origin, "source pathname")
        data = path.read_bytes()
        require(data == (ROOT/origin).read_bytes(), "contribution differs: " + name)
        require(digest(data) == item["sha256"] == pin and len(data) == item["bytes"], name)
        result[name] = data
    require(result.keys() == PINS.keys(), "incomplete inputs")
    return result


def parse_data(terms, degree):
    result = {}
    for t in terms:
        wanted = {"monomial", "coefficient"}
        if degree == 2:
            wanted.add("parameterPower")
            require(type(t["parameterPower"]) is int and t["parameterPower"] == 0,
                    "nonconstant parameter")
        require(set(t) == wanted, "unexpected term fields")
        powers = t["monomial"]
        require(type(powers) is list and len(powers) <= degree and
                all(type(i) is int and 1 <= i <= 138 for i in powers), "support")
        m = tuple(powers)
        require(m == tuple(sorted(m)) and m not in result, "unordered or duplicate term")
        require(re.fullmatch(r"-?[1-9][0-9]*", t["coefficient"]), "integer coefficient")
        result[m] = int(t["coefficient"])
    require(bool(result), "zero row")
    return result


def data_rows(data):
    require(set(data) == {"variables", "input", "parameter", "coordinates", "residuals"},
            "unexpected table fields")
    require(data["variables"] == 138 and data["input"] == 1 and
            data["coordinates"] == coordinate_order(), "coordinate ledger or input changed")
    require(data["parameter"] == "C=193^10; gamma tag 7; f amplification 1; "
            "Z amplification 20; Z register exponent 27", "another member")
    rows = data["residuals"]
    require(len(rows) == len({r["name"] for r in rows}) == 116, "row census")
    require(all(set(r) == {"name", "terms"} for r in rows), "unexpected row fields")
    return [(r["name"], parse_data(r["terms"], 2)) for r in rows]


PREFIX = re.compile(r"([+-]?)([1-9][0-9]*)?(\\varpi\^\{([1-9][0-9]?)\})?")
VARIABLE = re.compile(r"x_\{([1-9][0-9]{0,2})\}(\^2)?")


def printed_polynomial(expression):
    out = {}
    pos = 0
    while pos < len(expression):
        term = PREFIX.match(expression, pos)
        sign, coeff, param, power = term.groups()
        require(pos == 0 or sign, "missing sign")
        pos = term.end()
        m = []
        while (token := VARIABLE.match(expression, pos)):
            i = int(token[1])
            require(1 <= i <= 138, "unbound variable")
            m.extend([i]*(2 if token[2] else 1))
            pos = token.end()
        require(coeff or param or m, "empty term or unrecognized syntax")
        require(m == sorted(m) and len(m) <= 2 and tuple(m) not in out,
                "quadratic monomial repeated, unordered or out of range")
        exponent = int(power) if param else 0
        require(exponent in (0, 1, 2, 6, 7, 20, 21, 26, 27), "unrecognized power")
        out[tuple(m)] = (-1 if sign == "-" else 1)*int(coeff or 1)*193**exponent
    require(out, "empty polynomial")
    return out


def printed_rows(tex):
    sections = tex.split(r"\label{v23:table}")
    require(len(sections) == 2, "table section")
    after = sections[1]
    require(after.startswith("\nUse $\\varpi=193$ throughout the table."), "constant in table")
    begin = "\\begingroup\\small\n"
    end = "\\endgroup\n"
    require(begin in after and end in after, "missing table boundary")
    raw = after.split(begin, 1)[1].split(end, 1)[0]
    require(tex.count("% V23_ROW ") == tex.count("% V23_END_ROW") == 116,
            "manuscript row census")
    blocks = raw.split("% V23_END_ROW\n")
    require(len(blocks) == 117 and not blocks[-1], "extra or missing material")
    result = []
    for i, block in enumerate(blocks[:-1], 1):
        lines = block.splitlines()
        head = re.fullmatch(r"% V23_ROW ([1-9][0-9]*) ([A-Za-z0-9_.]+)", lines[0])
        require(head and int(head[1]) == i, f"header {i}")
        require(lines[1] == r"\begin{equation}\tag{Q"+str(i)+r"}\begin{aligned}" and
                lines[-1] == r"\end{aligned}\end{equation}", f"Q{i} display or tag")
        left = r"\mathcal U_{"+str(i)+r"}={}&"
        expr = "\n".join(lines[2:-1])
        require(expr.startswith(left), f"Q{i} left side")
        expr = expr[len(left):].replace("\\\\\n&{}", "")
        result.append((head[2], printed_polynomial(expr)))
    return result


def compare(rows, expected, source):
    for i, (a, b) in enumerate(zip(rows, expected, strict=True), 1):
        require(a == b, f"{source} differs at Q{i} ({b[0]})")


def expand(rows):
    poly = defaultdict(int)
    for _, r in rows:
        for (m, a), (n, b) in combinations_with_replacement(r.items(), 2):
            poly[tuple(sorted(m + n))] += a*b*(1 if m == n else 2)
    return {m: a for m, a in poly.items() if a}


def plain(poly):
    parts = []
    for m, a in sorted(poly.items()):
        factors = [f"x{i}" + (f"^{v}" if v > 1 else "") for i, v in Counter(m).items()]
        if abs(a) != 1 or not factors:
            factors.insert(0, str(abs(a)))
        parts.append(("-" if a < 0 else "+" if parts else "")+"*".join(factors))
    return "".join(parts).encode("ascii")


def verify(tex):
    data = inputs()
    rows = data_rows(read_json(data["quadrics.json"]))
    actual = printed_rows(tex)
    compare(actual, rows, "printed polynomial")
    ref = REFERENCE.read_bytes()
    require(digest(ref) == "e4ae76cf168cf634e9aa099d08cf1d9847e93dd165c26f8f07f09593cb551ff4",
            "unrecognized Version 22 reference")
    compare(direct_rows(read_json(ref)["residuals"]), rows, "direct field equations")
    poly = expand(actual)
    supplied = read_json(data["polynomial.json"])
    require(set(supplied) == {"variables", "terms"} and supplied["variables"] == 138,
            "expanded JSON schema")
    require(poly == parse_data(supplied["terms"], 4), "expanded coefficients differ")
    literal = plain(poly)
    require(literal == data["expanded138.txt"] and len(literal) == 53652, "plain text")
    support = {i for m in poly for i in m}
    require(support == set(range(1, 139)), "expanded support")
    largest = max(map(abs, poly.values()))
    require(largest.bit_length() == 413 and len(poly) == 2252, "coefficient census")
    require(max(map(len, poly)) == 4 and poly[(1, 1, 1, 1)] == gcd(*poly.values()) == 1,
            "degree, input coefficient or content")
    return dict(input=1, variables=len(support), witnesses=len(support)-1,
                quadratic_rows=len(actual), row_terms=sum(len(p) for _, p in actual),
                gamma_rows=[66, 67], direct_comparisons=len(rows), degree=max(map(len, poly)),
                monomials=len(poly), coefficient_bits=largest.bit_length(),
                largest_absolute_coefficient=str(largest), content=gcd(*poly.values()),
                input_fourth_power_coefficient=poly[(1, 1, 1, 1)],
                plain_bytes=len(literal), plain_sha256=digest(literal),
                quadrics_sha256=digest(data["quadrics.json"]))
