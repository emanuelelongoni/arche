"""Reassemble an offline reading and explain which judgements need another look."""
import argparse
from hashlib import sha256
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re

import yaml

from source import unique
from study_evidence import check_page

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "library"


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def passage(page, name):
    start, stop = f"<!-- reading:{name} -->", f"<!-- /reading:{name} -->"
    if page.count(start) != 1 or page.count(stop) != 1 or page.index(stop) < page.index(start):
        raise ValueError(f"Missing or ambiguous passage {name}")
    return page.split(start)[1].split(stop)[0]


def atom(key):
    path, = (LIB / "atoms").glob(f"*/{key}.yaml")
    result = yaml.safe_load(path.read_text(encoding="utf-8"))
    if result["id"] != key:
        raise ValueError(f"Wrong draft at {key}")
    return result


class Reading:
    """Each review belongs to one set of inputs, including the uses of prior work."""

    def __init__(self):
        self.checks = {}

    def add(self, key, name, content, uses):
        if key in self.checks or not set(uses) <= self.checks.keys() or not all(uses.values()):
            raise ValueError(f"{key}: repeated check or unresolved dependency")
        own = digest([key, name, content, uses])
        inputs = {k: self.checks[k]["basis"] for k in uses}
        self.checks[key] = dict(name=name, own=own, uses=uses, basis=digest([own, inputs]))

    def file(self, path):
        if path not in self.checks:
            self.add(path, path, sha256((ROOT / path).read_bytes()).hexdigest(), {})

    def formal(self, route, key, source, endpoint, proof):
        test = "tests/" + route.replace("-", "_") + ".lean"
        if (endpoint not in (ROOT / source).read_text(encoding="utf-8") or
                endpoint not in (ROOT / test).read_text(encoding="utf-8")):
            raise ValueError(f"{key}: missing import check for {endpoint}")
        # These checks enter through Arche and the public Lessons index.
        # Require the declared path explicitly, even when a sibling module
        # happens to import the certificate too. A changed index needs replay.
        inputs = {}
        module = ".".join(Path(source).relative_to("lean").with_suffix("").parts)
        for importer, imported in ((test, "Arche"), ("lean/Arche.lean", "Arche.Lessons"),
                                   ("lean/Arche/Lessons.lean", module)):
            header = (ROOT / importer).read_text(encoding="utf-8").splitlines()
            for line in header:
                command = line.partition("--")[0].strip()
                if not command:
                    continue
                if command == f"import {imported}":
                    break
                if not command.startswith("import "):
                    raise ValueError(f"{importer}: expected import {imported} in the header")
            else:
                raise ValueError(f"{importer}: missing import {imported}")
            inputs[importer] = f"Replay the import of {imported}."
        for pin in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            inputs["lean/" + pin] = "Rebuild with the changed pin."
        # The local certificate modules use one import per line. External
        # imports are covered by the pinned Lake environment.
        pending = [source]
        while pending:
            path = pending.pop()
            if path in inputs:
                continue
            inputs[path] = "Rebuild the certificate."
            body = (ROOT / path).read_text(encoding="utf-8")
            for module in re.findall(r"^import (Arche[.\w]+)", body, flags=re.MULTILINE):
                pending.append("lean/" + module.replace(".", "/") + ".lean")
        for path in inputs:
            self.file(path)
        self.add(key + ".lean", f"Lean alignment for {endpoint}", proof, inputs)

    def compare(self, earlier):
        for key, row in self.checks.items():
            previous = earlier.get(key)
            if previous is not None and (not isinstance(previous, dict) or any(
                    not isinstance(previous.get(field), str) or
                    not re.fullmatch("[a-f0-9]{64}", previous[field]) for field in ("own", "basis"))):
                raise ValueError(f"{key}: invalid previous digest")
            causes = []
            for item, reason in row["uses"].items():
                prior = self.checks[item]
                if prior["state"] != "unchanged":
                    for chain in prior["causes"]:
                        causes.append(f"{reason} ← {chain}")
            if not previous or previous["own"] != row["own"]:
                causes.append(row["name"])
            same = previous and previous["basis"] == row["basis"]
            if previous and not same:
                row["previous"] = previous["basis"]
            row["state"] = "unchanged" if same else "recheck" if previous else "new"
            row["causes"] = list(dict.fromkeys(causes))


class QuestionScopes(HTMLParser):
    """Match the reading markers to the elements kept by conjugators.js."""

    def __init__(self):
        super().__init__()
        self.stack = []
        self.events = []

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if len(fields) != len(attrs):
            raise ValueError(f"Ambiguous scope or control attributes on {tag}")
        role = None
        if tag == "main":
            if (fields.get("data-question") != "conjugators" or
                    'data-default="every"' not in self.get_starttag_text()):
                raise ValueError("Missing or ambiguous default scope for the conjugation question")
            role = "main"
        elif "data-scope" in fields:
            scope = fields["data-scope"]
            if tag == "a":
                role = f'link {scope} {fields.get("href")}'
            elif tag == "div":
                role = ("task " if "data-public" in fields else "help ") + str(scope)
            else:
                raise ValueError(f"Unexpected scope on {tag}")
        elif "data-help" in fields:
            role = f'{tag} {fields["data-help"]}'
        if role:
            self.events.append(role)
        if tag not in ("meta", "link", "input", "br", "hr", "img"):
            self.stack.append((tag, role))

    def handle_endtag(self, tag):
        if not self.stack or self.stack[-1][0] != tag:
            raise ValueError(f"Unmatched {tag} in scoped reading")
        _, role = self.stack.pop()
        if role:
            self.events.append("/" + role)

    def handle_comment(self, data):
        marker = re.fullmatch(r"(/?)reading:((?:one|every)-[a-z]+)", data.strip())
        if marker:
            self.events.append(marker[1] + marker[2])

    def check(self, page):
        self.feed(page)
        self.close()
        expected = ["main"]
        for current, other in (("every", "one"), ("one", "every")):
            link = f"link {current} ?scope={other}#question"
            expected.extend([link, "/" + link])
        for scope in ("one", "every"):
            expected.extend([f"{scope}-exercise", f"task {scope}", f"/task {scope}", f"/{scope}-exercise"])
        for scope in ("one", "every"):
            expected.extend([f"help {scope}", f"{scope}-hints",
                             "details first", "/details first", "details second", "/details second",
                             f"/{scope}-hints", f"{scope}-solution", "details solution",
                             "/details solution", f"/{scope}-solution", f"/help {scope}"])
        expected.append("/main")
        if self.stack or self.events != expected:
            raise ValueError("Check the scope of each question, link, hint and solution against its markers")


def validate_conjugators(page, spec, lookup):
    """Check the selected problem, witness and answer against the live drafts."""
    QuestionScopes().check(page)
    targets = spec["successors"]
    if (set(targets) != {"one", "every"} or targets.keys() != spec["assumptions"].keys() or
            len(set(targets.values())) != 2 or
            spec["retired"] in targets.values()):
        raise ValueError("Both distinct successors must survive the split")
    # The published clauses are short, versioned quotations from our own
    # tasks. A copy edit outside them does not revise the mathematical target.
    for variant, clause in spec["assumptions"].items():
        exercise = passage(page, f"{variant}-exercise")
        if f'<div data-scope="{variant}" data-public>' not in exercise or clause not in exercise:
            raise ValueError(f"{variant}: missing or changed hypothesis. Reconcile the task first.")
    for key, verb, scope in (("witness", "refutes", "one"), ("proof", "solves", "every")):
        check = spec["checks"][key]
        answer = passage(page, f"{scope}-solution")
        draft = lookup(check["atom"])
        if not draft or check.get(verb) != scope or draft.get(verb) != targets[scope]:
            raise ValueError(f"{key}: wrong {verb} target")
        for name in (check["atom"], targets[scope]):
            target = lookup(name)
            if not target or f'../atoms/{target["cluster"]}/{name}.yaml"' not in answer:
                raise ValueError(f"{key}: expected a link to {name}")
        if f'../../{spec["lean"]}">{check["endpoint"]}</a>' not in answer:
            raise ValueError(f'{key}: expected {check["endpoint"]}')


EXTREMA = (
    ("pushout", "coarsest", "finest", "lamp"),
    ("pullback", "finest", "coarsest", "record"),
)


def validate_attachment(page, lookup):
    """Match both visible rules to live proofs and keep refutations out of prerequisites."""
    for section in ("construction", "task", "help", "record", "lamp", "practice", "history"):
        passage(page, section)
    transfer = lookup("top.limits.attachment.transfer.proof")
    solution = lookup("x.top.limits.switches.solution")
    if not transfer or not solution:
        raise ValueError("Missing attachment argument or practice")
    inputs = {edge["atom"] for edge in transfer.get("requires", [])}
    evidence = passage(page, "evidence")
    for index, (shape, old, repair, _) in enumerate(EXTREMA):
        prefix = "top.limits." + shape + "."
        candidate, correction = prefix + old, prefix + repair
        # Both worked passages first leave the quotient, then enter the
        # subspace. Merely finding both labels would accept an exchange.
        for block in ("transfer", "rules"):
            rules = re.findall(r'<strong data-rule="([^"]+)">([^<]+)</strong>', passage(page, block))
            if len(rules) != len(EXTREMA) or rules[index] != (correction, repair):
                raise ValueError(f"Check {correction} in the attachment {block}")
        if (correction not in inputs or candidate in inputs or
                (lookup(correction + ".proof") or {}).get("proves") != correction or
                (lookup(candidate + ".witness") or {}).get("refutes") != candidate):
            raise ValueError(f"Check {correction} and the rejected {candidate} in the attachment")
        for key in (candidate + ".witness", correction + ".proof"):
            if f'../atoms/top-limits/{key}.yaml"' not in evidence:
                raise ValueError(f"Missing evidence for {key}")
    for draft, field, target, endpoint in (
        (transfer, "proves", "top.limits.attachment.transfer", "carryReading"),
        (solution, "solves", "x.top.limits.switches", "twoSwitches"),
    ):
        cert = draft.get("lean", {})
        if (draft.get(field) != target or cert.get("declaration") != "Arche.TopologyTests." + endpoint or
                f'../../{cert["path"]}">{endpoint}</a>' not in evidence or
                f'../atoms/top-limits/{draft["id"]}.yaml"' not in evidence or
                any(lookup(e["atom"])["kind"] == "refuted-claim" for e in draft["requires"])):
            raise ValueError(f"Check {target} against {endpoint}")


def check_revision_pages(library, catalog, candidate):
    """Participate in ordinary validation and the candidate HTML check."""
    addition = library / "study/attachment.html"
    matched = False
    if addition.exists() or "top.limits.attachment.transfer.proof" in catalog:
        validate_attachment(addition.read_text(encoding="utf-8"), catalog.get)
        if candidate and Path(candidate).name == addition.name:
            validate_attachment(Path(candidate).read_text(encoding="utf-8"), catalog.get)
            matched = True
    registration = library / "evidence/revisions/conjugators.json"
    page = library / "study/conjugators.html"
    if not (page.exists() or registration.exists()):
        return matched
    spec = load(registration)
    validate_conjugators(page.read_text(encoding="utf-8"), spec, catalog.get)
    if candidate and Path(candidate).name == page.name:
        validate_conjugators(Path(candidate).read_text(encoding="utf-8"), spec, catalog.get)
        return True
    return matched


def conjugators(page, spec, scope):
    reading = Reading()
    for key, check in spec["checks"].items():
        content = {}
        if key == "hypothesis":
            content["scope"] = scope
            content["assumption"] = spec["assumptions"][scope]
            content["target"] = atom(spec["successors"][scope])
        if "atom" in check:
            content["atom"] = atom(check["atom"])
        if "passage" in check:
            content["passage"] = passage(page, check["passage"].format(scope=scope))
        reading.add(key, check["name"], content, check.get("uses", {}))
        if "endpoint" in check:
            draft = content["atom"]
            target = draft.get("refutes") or draft.get("solves")
            evidence = [draft, atom(target)] if target else draft
            reading.formal("conjugators", key, spec["lean"], check["endpoint"], evidence)
    return reading


def attachment(page, *, disputed=False):
    """Compare two choices of input on today's lesson. Never publish the rejected rules."""
    reading = Reading()
    reading.add("construction", "The attaching square and matching pairs", [
        passage(page, "construction"), atom("top.limits.attachment"),
        atom("top.limits.pushout"), atom("top.limits.pullback")], {})
    reading.add("task", "The continuous reading", [
        passage(page, "task"), atom("x.top.limits.attachment")],
        {"construction": "Keep the class maps and both projections."})
    reading.add("help", "Hints", passage(page, "help"),
                {"task": "Check the identity hints against the requested direction."})

    rules = {}
    for shape, old, repair, trial in EXTREMA:
        family = "top.limits." + shape + "."
        candidate, correction = family + old, family + repair
        witness = atom(candidate + ".witness")
        proof = atom(correction + ".proof")
        selected = atom(candidate if disputed else correction)
        rules[shape] = [selected, proof, atom(family + "test.proof")]
        reading.add(shape, f"{shape.title()} · {selected['id']}", rules[shape],
                    {"construction": "Check admissibility on the fixed legs."})
        reading.add(trial, f"Test the {trial}", [
            passage(page, trial), atom(candidate), witness, atom(family + "factor.proof")],
            {shape: "Check exactly which inclusion fails."})
        for key, draft in ((shape, proof), (trial, witness)):
            cert = draft["lean"]
            reading.formal("topology", key, cert["path"], cert["declaration"].split(".")[-1],
                           [draft, selected if key == shape else atom(candidate)])

    reading.add("rules", "Derivation of the two rules", passage(page, "rules"),
                {"pushout": "Test the identity out.", "pullback": "Test the identity in."})
    proof = atom("top.limits.attachment.transfer.proof")
    transfer = [proof, atom(proof["proves"]), atom("x.top.limits.attachment.solution")]
    reading.add("transfer", "Attachment · transport the reading", [passage(page, "transfer"), transfer],
                {"task": "Use the given middle map.", "pushout": "Leave the quotient at j and k.",
                 "pullback": "Enter the subspace at both projections."})
    reading.formal("attachment", "transfer", proof["lean"]["path"], "carryReading", [transfer, rules])

    solution = atom("x.top.limits.switches.solution")
    practice = [atom(solution["solves"]), solution]
    reading.add("practice", "Revisit the four cases", [passage(page, "practice"), practice],
                {"record": "Use the matching pairs.", "lamp": "Encode the lamp as a pair."})
    # This solution uses the quotient directly, not the finest rule.
    reading.formal("attachment", "practice", solution["lean"]["path"], "twoSwitches",
                   [practice, rules["pullback"], atom("top.limits.pushout.factor.proof")])
    # Also track the page as a whole. A detour or an entry link can change
    # without changing a proof or any of the marked answer passages.
    reading.add("return", "Correction and return", [page, atom("top.limits.labels")],
                {"rules": "Compare the directions with page 86.", "practice": "Revisit the switches.",
                 "transfer": "Return to the two identities.", "help": "Keep the proof optional."})
    return reading


def report(revision):
    if revision["route"] in ("attachment", "one-way"):
        heading = revision["comparison"]
    else:
        links = " · ".join(f'<a href="?scope={scope}#question">{scope} · {escape(key)}</a>'
                           for scope, key in revision["successors"].items())
        disposition = (f'Retired {escape(revision["retired"])} · {links}'
                       if "retired" in revision else f'Original target · {escape(revision["target"])}')
        heading = f'Comparison for {revision["scope"]} conjugator · {disposition}'
    changes = []
    for key, row in revision["checks"].items():
        if "/" in key and row["state"] == "unchanged":
            continue
        # The JSON preserves every full path. Show the role of each direct
        # input once here, with the original change at the end of the chain.
        causes = [f'{reason} ← {revision["checks"][item]["name"]}'
                  for item, reason in row["uses"].items()
                  if revision["checks"][item]["state"] != "unchanged"]
        roots = dict.fromkeys(path.split(" ← ")[-1] for path in row["causes"])
        reasons = " ".join(causes)
        if roots:
            reasons += " · Changed inputs · " + ", ".join(roots)
        changes.append(f'<li><strong>{escape(row["name"])}</strong> · {row["state"]} {escape(reasons)}</li>')
    return f"""<details class="evidence">
      <summary>Inspect the changes · Includes answers</summary>
      <div>
        <p>{heading}</p>
        <p>Follow each reason back to its source. Unchanged inputs carry no automatic
          review, study credit or owner acceptance.</p>
        <ul>{''.join(changes)}</ul>
      </div>
    </details>"""


class Solutions(HTMLParser):
    """Select the actual worked answer enclosing each evidence disclosure."""

    def __init__(self, source):
        super().__init__()
        self.lines = source.splitlines(keepends=True)
        self.stack = []
        self.answers = {}
        self.feed(source)
        self.close()
        if self.stack:
            raise ValueError("Unclosed answer")

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "details":
            start = self.getpos()[0] - 1 if attrs.get("class") == "solution" else None
            self.stack.append((start, []))
        if tag == "ol" and "data-proof" in attrs:
            for start, keys in reversed(self.stack):
                if start is not None:
                    keys.append(attrs["data-proof"])
                    return
            raise ValueError("Proof map outside its solution")

    def handle_endtag(self, tag):
        if tag == "details":
            if not self.stack:
                raise ValueError("Unmatched disclosure")
            start, keys = self.stack.pop()
            for key in keys:
                self.answers[key] = ("".join(self.lines[start:self.getpos()[0]]), keys)


def inspected(page, route):
    """Use exactly the proof maps accepted by the evidence inspector."""
    proofs = load(LIB / f"evidence/routes/{route}.json")
    catalog = {key: atom(key) for key in proofs}
    for key in proofs:
        proof = catalog[key]
        for target in [proof["proves"], *(edge["atom"] for edge in proof["requires"])]:
            if target not in catalog:
                catalog[target] = atom(target)
    check_page(page, proofs, catalog)
    reading = Reading()
    solutions = Solutions(page.read_text(encoding="utf-8"))
    for key, steps in proofs.items():
        proof = catalog[key]
        inputs = [catalog[edge["atom"]] for edge in proof["requires"]]
        cert = proof["lean"]
        evidence = [proof, catalog[proof["proves"]], inputs, steps]
        reading.formal(route, key, cert["path"], cert["declaration"].split(".")[-1], evidence)
        reading.add(key, f"Independent reading of {key}", evidence, {})
    for key, (answer_text, keys) in solutions.answers.items():
        reading.add(key + ".lesson", f"Worked answer for {key}", answer_text,
                    {proof: f"Re-read this use of {proof}." for proof in keys})
    if route == "one-way":
        # Both exercises are reachable in the same visit, with different
        # versions of the hypothesis. Track the actual detours, even when
        # the starting point was the generator or coset question.
        detour = (LIB / "study/conjugators.html").read_text(encoding="utf-8")
        spec = load(LIB / "evidence/revisions/conjugators.json")
        validate_conjugators(detour, spec, atom)
        document = page.read_text(encoding="utf-8")
        for scope in ("one", "every"):
            if f'href="conjugators.html?scope={scope}#question"' not in document:
                raise ValueError(f"Missing return to {scope} conjugator")
            checks = conjugators(detour, spec, scope).checks
            reading.add("visit-" + scope, f"Question for {scope} conjugator",
                        [checks["lesson"]["basis"], checks["finite"]["basis"]], {})
        reading.add("repairs", "Compare the repairs", passage(document, "repairs"), {
            "visit-one": "Try one change, then make the subgroup finite.",
            "visit-every": "Check the hypothesis used at the inverse."})
        for name, key in (("ruler", "units"), ("letters", "generators"), ("transfer", "sides")):
            task = "x.grp.cosets.one-way-" + name
            answer = atom(task + ".solution")
            inputs = ["grp.cosets.one-way-" + key + ".proof.lesson"]
            if name != "letters":
                inputs.append("repairs")
            reading.add(task, "Task and return · " + name,
                        [passage(document, name), atom(task), answer, atom("grp.cosets.one-way-dilation")],
                        {k: "Check the wording and the return." for k in inputs})
    return reading


def annotate(page, revision):
    def verdict(match):
        key = match[1]
        row = revision["checks"][key]
        formal = revision["checks"][key + ".lean"]
        answer = revision["checks"][key + ".lesson"]
        previous = (f' Previous inputs <code>{escape(row["previous"][:16])}</code>. '
                    if "previous" in row else "")
        evidence = escape(" / ".join(formal["causes"]))
        return (match[0] + f'<p>{escape(row["name"])} · {row["state"]}. '
                f'Review applies only to inputs <code>{row["basis"][:16]}</code>. '
                f'{previous}No previous verdict is awarded here.</p>'
                f'<p>Worked answer · {answer["state"]} {escape(" / ".join(answer["causes"]))}</p>'
                f'<p>Lean alignment · {formal["state"]} {evidence}</p>')

    return re.sub(r'<ol data-proof="([^"]+)">.*?</ol>', verdict, page, flags=re.DOTALL)


def assemble(route, scope, since):
    path = LIB / f"study/{route}.html"
    page = path.read_text(encoding="utf-8")
    if route == "conjugators":
        spec = load(LIB / "evidence/revisions/conjugators.json")
        validate_conjugators(page, spec, atom)
        reading = conjugators(page, spec, scope)
        previous = conjugators(page, spec, "one").checks
        revision = dict(scope=scope, target=spec["retired"], successors={})
        if scope == "every":
            revision.update(target=spec["successors"][scope], retired=spec["retired"],
                            successors=spec["successors"])
    elif route == "attachment":
        validate_attachment(page, atom)
        reading = attachment(page)
        previous = attachment(page, disputed=True).checks if not since else {}
        comparison = ("Compare with the supplied earlier attachment report." if since else
                      "What if the two refuted rules were used in today’s lesson? "
                      "This comparison models a change of inputs. It records no past visit or build.")
        revision = dict(target="x.top.limits.attachment", successors={}, comparison=comparison)
    else:
        reading = inspected(path, route)
        previous = {}
        revision = {}
    if since:
        earlier = load(since)
        if earlier["route"] != route:
            raise ValueError(f"{route}: cannot reuse another reading's history")
        if (route == "conjugators" and earlier["target"] != revision["target"] and
                earlier["target"] != revision.get("retired")):
            raise ValueError("No matching retired target for this comparison")
        previous = earlier["checks"]
    reading.compare(previous)
    revision.update(route=route, checks=reading.checks)
    # The report and local links belong to this copy. Keep questions and all
    # downloads usable with file: URLs straight out of the checkout.
    page = re.sub(r'(href|src)="(?![#?])', r'\1="../../library/study/', page)
    if route == "conjugators":
        page = page.replace('data-default="every"', f'data-default="{scope}"')
    if route in {"conjugators", "attachment"}:
        page = page.replace("<!-- revisions -->", report(revision))
    else:
        page = annotate(page, revision)
        if route == "one-way":
            revision["comparison"] = "One change, every change and the return to cosets."
            page = page.replace("<!-- revisions -->", report(revision))
    output = ROOT / "build/study" / (route + "-" + digest([revision, page])[:16])
    output.parent.mkdir(exist_ok=True, parents=True)
    output.with_suffix(".json").write_text(json.dumps(revision, indent=2, ensure_ascii=False) + "\n",
                                           encoding="utf-8")
    output.with_suffix(".html").write_text(page, encoding="utf-8")
    return output.with_suffix(".html").relative_to(ROOT)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    routes = sorted(path.stem for path in (LIB / "evidence/routes").glob("*.json"))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scope", choices=("one", "every"), default="every")
    modes.add_argument("--route", choices=["attachment", *routes], help="reassemble a registered reading")
    parser.add_argument("--since", type=Path, help="compare with the JSON beside an earlier preview")
    args = parser.parse_args()
    try:
        print(assemble(args.route or "conjugators", args.scope, args.since))
    except (ValueError, KeyError, OSError) as exc:
        parser.error(str(exc))
