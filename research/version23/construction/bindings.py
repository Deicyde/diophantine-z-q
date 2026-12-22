"""Check the scope of the author comparisons. No reviewer decision is inferred."""
from direct import require
from tables import HERE, ROOT, SOURCE, UPSTREAM, digest, read_json

SECTIONS = {"source_hypotheses", "constructed_objects", "index_domain_coverage",
            "transition_maps", "limiting_object_identity", "coefficient_conventions",
            "local_conditions", "exceptional_cases", "downstream_consumption"}
TOPICS = {"V23-points-and-poles", "V23-local-comparisons", "V23-split-specialization",
          "V23-aggregate-and-Pell", "V23-simultaneous-primes",
          "V23-Chatelet-and-second-conic", "V23-retained-175"}


def verify(tex, output):
    here = HERE.parent
    require(output == (here/"FINITE-CHECKS.json").read_bytes(), "finite check record")
    data = read_json((here/"APPLICATIONS.json").read_bytes())
    require(data["schema"] == "version23-application-comparisons/v1", "comparison schema")
    require(data["manuscript"] == dict(path=SOURCE.relative_to(ROOT).as_posix(),
                                      sha256=digest(tex)), "comparison manuscript")
    lines = tex.splitlines(True)

    def verify_span(span):
        i, j = span["start_line"], span["end_line"]
        require(1 <= i <= j <= len(lines), "line interval")
        require(digest(b"".join(lines[i-1:j])) == span["sha256"], "passage binding")

    def verify_pin(pin, path):
        require(pin == dict(path=path.relative_to(ROOT).as_posix(),
                            sha256=digest(path.read_bytes())), "evidence: "+path.name)

    sources = data["sources"]
    verify_pin(sources["system"], HERE/"INPUTS.json")
    verify_pin(sources["contribution"], ROOT/UPSTREAM/"SOURCE-PINS.json")
    readings = read_json((here/"SOURCE-READINGS.json").read_bytes())["sources"]
    external = ("tyz", "stevenhagen", "redei55", "redei60", "li", "ctssd", "bb-ideas")
    require([sources[k] for k in external] == readings, "source observations")
    for key in set(sources) - set(external) - {"system", "contribution"}:
        item = sources[key]
        require(item["locator"] and item["manuscript_spans"], "retained locator")
        for part in item["manuscript_spans"]:
            verify_span(part)
    for key, name in (("map", "DEPENDENCIES.md"), ("audit", "ARITHMETIC-AUDIT.md"),
                      ("finite", "FINITE-CHECKS.json"), ("ledger", "RETAINED-EDITS.json"),
                      ("corrections", "CORRECTIONS.md")):
        verify_pin(data["evidence"][key], here/name)
    apps = data["contracts"]
    require(len(apps) == len(TOPICS) and {x["id"] for x in apps} == TOPICS, "coverage")
    for app in apps:
        require(app["manuscript"] == data["manuscript"], "application manuscript")
        spans = app["manuscript_spans"]
        require({s["role"] for s in spans} == {"construction", "application", "consumer"},
                "roles: "+app["id"])
        for part in spans:
            verify_span(part)
        require(set(app["obligations"]) == SECTIONS, "obligations: "+app["id"])
        for note in app["obligations"].values():
            require(note["status"] == "author comparison", "scope")
            require(all(note[k].strip() for k in ("required", "constructed", "justification")),
                    "empty comparison")
            require(set(note["sources"]) == set(app["sources"]) <= sources.keys() and
                    set(note["evidence"]) == set(app["evidence"]) <= data["evidence"].keys()
                    and note["sources"] and note["evidence"], "comparison references")
