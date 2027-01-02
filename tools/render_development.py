#!/usr/bin/env python3
"""Render a development to one HTML file for reading. Stage 1 trial tool, iteration 2.

    python3 tools/render_development.py library/developments/<id>.md [out.html] [--assets DIR]

A development is Markdown with YAML front matter and line directives:

    ::atom <id>        show the atom's body from the library
    ::problem <id>     show a problem; its solution atom is folded away
    ::check <name>     an interactive check, read from <id>/checks/<name>.yaml beside the source

What the renderer does to atom bodies (display only; the YAML is not changed):

- A tagged reference [[atom-id]] shows the target's title: its opening bold heading, else a
  technique's `details.name`, else "Witness for ..." of the claim a witness refutes, else the ID.
  If the target is on the page the reference links to it.
- A line that starts with an item label such as (a) or (iv) becomes a list item.
- A paragraph that opens with an italic phrase ("*Step 3. ...*") shows that phrase as a run-in
  heading; a line that is only an italic phrase ("*Part 1.*") shows as a small subheading.

Checks. Each check record gives a `form` and an answer key; the page marks the answer in the
browser with no server. Forms implemented: number, table, expression, choice, blanks, match,
locate. `expression` answers are compared after this normalisation, applied to the reader's
answer and to every accepted answer alike:

  1. remove dollar signs, TeX spacing commands (\\, \\; \\: \\! and backslash-space) and all
     whitespace;
  2. \\cap becomes the symbol for intersection; \\cdot, the middle dot and * are removed, so a
     product is plain juxtaposition;
  3. the superscript minus-one, ^{-1} and ^(-1) all become ^-1; \\prime, the typographic
     apostrophe and the prime symbol become ';
  4. braces and underscores are removed, so A_3, A3 and A_{3} agree.

Two answers are equal if their normalised strings are equal. The normalisation decides
spelling, not mathematics: an answer that is equal in the group but written differently (for
instance as a product the key does not list) is marked wrong, which is why a check lists every
spelling it accepts.

By default the page loads marked 12.0.2 and KaTeX 0.16.11 from a CDN, so it needs a network
connection to typeset. With --assets DIR, holding marked.min.js, katex.min.js, katex.min.css and
fonts/*.woff2 from those same versions, they are inlined (fonts as data URIs) and the page works
offline as one file.
"""
import base64
import html
import json
import pathlib
import re
import sys

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
KIND = {"definition": "Definition", "statement": "Statement", "proof": "Proof", "example": "Example",
        "refuted-claim": "A false claim", "witness": "Witness", "comparison": "Comparison",
        "technique": "Technique", "problem": "Problem", "solution": "Solution", "explanation": "Explanation"}
FORMS = {"number", "table", "expression", "choice", "blanks", "match", "locate", "order"}
CAPABILITIES = {"read", "state", "recognise", "apply", "select", "reconstruct", "explain"}


def catalogue():
    return {p.stem: p for p in (ROOT / "library/atoms").glob("*/*.yaml")}


class Library:
    def __init__(self):
        self.cat = catalogue()
        self.cache = {}
        self.on_page = set()

    def load(self, atom_id):
        if atom_id not in self.cat:
            sys.exit(f"unknown atom: {atom_id}")
        if atom_id not in self.cache:
            self.cache[atom_id] = yaml.safe_load(self.cat[atom_id].read_text())
        return self.cache[atom_id]

    def title(self, atom_id, depth=0):
        """The title-like heading of an atom, as Markdown, with nested references resolved once."""
        if atom_id not in self.cat:
            return atom_id
        a = self.load(atom_id)
        m = re.match(r"\s*\*\*(.+?)\*\*", a["body"], re.S)
        if a.get("title"):
            t = a["title"]
        elif m:
            t = m.group(1).strip().rstrip(".").strip()
        elif a["kind"] == "technique" and (a.get("details") or {}).get("name"):
            t = a["details"]["name"]
        elif a["kind"] == "witness" and a.get("refutes") and depth == 0:
            t = "Witness for: " + self.title(a["refutes"], depth + 1)
        else:
            return atom_id
        if depth == 0:
            t = REF.sub(lambda r: r.group(2) or self.title(r.group(1), depth + 1), t)
        else:
            t = REF.sub(lambda r: r.group(2) or r.group(1), t)
        return t

    def refs(self, md):
        """Replace [[id]] by the target's title and [[id|words]] by the words, as a link when the target is on the page."""
        def sub(m):
            target = m.group(1)
            if target not in self.cat:
                sys.exit(f"tagged reference to an unknown atom: {target}")
            t = m.group(2) or self.title(target)
            if target in self.on_page:
                return f'<a class="ref" href="#{html.escape(target)}" title="{html.escape(target)}">{t}</a>'
            return f'<span class="ref" title="{html.escape(target)}">{t}</span>'
        return REF.sub(sub, md)


# A reference to an atom, with words of its own after a bar where the sentence wants them.
REF = re.compile(r"\[\[([^\]|]+)(?:\|([^\]]+))?\]\]")
ITEM = re.compile(r"^\(((?:[a-h])|(?:i{1,3}|iv|v|vi{0,3}|ix|x))\)\s+", re.M)
RUNIN = re.compile(r"^\*(?!\*)([^*\n]+?)\*(?=\s|$)", re.M)


def shape(md):
    """Display conventions for atom bodies: item lists, run-in headings, part subheadings."""
    md = ITEM.sub(lambda m: f'- <span class="pl">({m.group(1)})</span> ', md)
    md = re.sub(r"^\*(?!\*)([^*\n]+?)\*[ \t]*$", r'<div class="parthead">\1</div>', md, flags=re.M)
    return RUNIN.sub(r'<span class="runin">\1</span>', md)


def steps_of(body):
    """Split a proof body into (step id, markdown) chunks at its '*Step n.' headings."""
    parts = re.split(r"(?m)^(?=\*Step \d+\.)", body)
    out = []
    for p in parts:
        m = re.match(r"\*Step (\d+)\.", p)
        if m:
            out.append((f"s{m.group(1)}", p.strip()))
    return out


TEX_TEXT = [(r"\bigl", ""), (r"\bigr", ""), (r"\lbrace", "{"), (r"\rbrace", "}"), (r"\cap", "∩"),
            (r"\cdot", "·"), (r"\,", ""), (r"\ ", " "), (r"^{-1}", "⁻¹"), ("_", ""), ("$", "")]


def tex_text(s):
    """Plain text for a short TeX option, for use inside a <select>."""
    for a, b in TEX_TEXT:
        s = s.replace(a, b)
    s = re.sub(r"\(([0-9 ]+)\)", lambda m: "(" + " ".join(m.group(1).split()) + ")", s)
    s = re.sub(r"\(([0-9])([0-9])([0-9]?)\)", lambda m: "(" + " ".join(c for c in m.groups() if c) + ")", s)
    return s.replace("\\", "")


def load_check(src, meta, name, lib):
    path = src.parent / meta["id"] / "checks" / f"{name}.yaml"
    if not path.exists():
        sys.exit(f"unknown check: {path}")
    c = yaml.safe_load(path.read_text())
    if not c["id"].startswith(meta["id"] + ".check-"):
        sys.exit(f"{path}: a check's ID must extend the development's")
    if c["form"] not in FORMS or c["capability"] not in CAPABILITIES:
        sys.exit(f"{path}: unknown form or capability")
    lib.load(c["about"]["atom"])
    return c


def parse(src, lib):
    """Return (front matter, blocks). A block is a dict with a 'type'."""
    text = src.read_text()
    _, fm, body = text.split("---\n", 2)
    meta = yaml.safe_load(fm)
    for a in meta.get("assumes", []):
        lib.load(a["atom"])
    blocks, prose = [], []

    def flush():
        if "".join(prose).strip():
            blocks.append({"type": "prose", "md": "\n".join(prose)})
        prose.clear()

    for line in body.split("\n"):
        if line.startswith("::atom "):
            flush()
            a = lib.load(line.split()[1])
            lib.on_page.add(a["id"])
            blocks.append({"type": "atom", "id": a["id"], "md": a["body"], "kind": KIND.get(a["kind"], a["kind"])})
        elif line.startswith("::problem "):
            flush()
            a = lib.load(line.split()[1])
            lib.on_page.add(a["id"])
            sol = lib.cat.get(a["id"] + ".solution")
            blocks.append({"type": "problem", "id": a["id"], "md": a["body"],
                           "solution": lib.load(a["id"] + ".solution")["body"] if sol else None})
        elif line.startswith("::check "):
            flush()
            blocks.append({"type": "check", "check": load_check(src, meta, line.split()[1], lib)})
        else:
            prose.append(line)
    flush()
    return meta, blocks


MATH = re.compile(r"\$\$(.+?)\$\$|\$(.+?)\$", re.S)


def protect(md, store):
    """Swap mathematics for placeholders so the Markdown parser cannot touch it."""
    def sub(m):
        display = m.group(1) is not None
        store.append({"tex": m.group(1) if display else m.group(2), "display": display})
        token = f"@@M{len(store) - 1}@@"
        return f"\n\n{token}\n\n" if display else token
    return MATH.sub(sub, md)


def check_data(c, lib, P):
    """The check as the page needs it: Markdown fields protected, answer key as data."""
    about = c["about"]
    d = {"id": c["id"], "form": c["form"], "capability": c["capability"],
         "about": P(lib.title(about["atom"])) + (f" (step {about['step'][1:] if re.fullmatch(r's[0-9]+', about['step']) else about['step']})" if about.get("step") else ""),
         "about_id": about["atom"], "question": P(c["question"]), "explanation": P(c["explanation"]),
         "lean": c.get("lean", {})}
    f = c["form"]
    if f == "number":
        d["answer"] = c["number"]["answer"]
    elif f == "table":
        t = c["table"]
        d["columns"] = [P(x) for x in t["columns"]]
        d["rows"] = [{"label": P(r["label"]), "answers": r["answers"]} for r in t["rows"]]
    elif f == "expression":
        e = c["expression"]
        keys = {"^{-1}": "⁻¹", "\\cap": "∩", "'": "′"}
        d.update(accept=e["accept"], keyboard=[keys.get(k, k) for k in e.get("keyboard", [])],
                 placeholder=e.get("placeholder", ""))
    elif f == "choice":
        ch = c["choice"]
        d.update(options=[P(o) for o in ch["options"]], answer=ch["answer"], multiple=ch.get("multiple", False))
    elif f == "blanks":
        b = c["blanks"]
        d["text"] = P(b["text"])
        d["items"] = [{"options": [tex_text(o) for o in it["options"]], "answer": it["answer"]} for it in b["items"]]
    elif f == "match":
        m = c["match"]
        d.update(left=[P(x) for x in m["left"]], right=[tex_text(x) for x in m["right"]], answer=m["answer"])
    elif f == "locate":
        proof = lib.load(c["locate"]["proof"])
        d["steps"] = [{"id": i, "md": P(shape(lib.refs(md)))} for i, md in steps_of(proof["body"])]
        if {s["id"] for s in d["steps"]} < set(c["locate"]["answer"]):
            sys.exit(f"{c['id']}: located steps missing from the proof")
        d["answer"] = c["locate"]["answer"]
    elif f == "order":
        d.update(items=[P(x) for x in c["order"]["items"]], answer=c["order"]["answer"])
    return d


PAGE = r"""<!doctype html>
<html lang="en-GB"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<style>
 body{margin:0;background:#fbfaf7;color:#1c1b19;font:19px/1.62 "Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif}
 main{max-width:36rem;margin:0 auto;padding:4.5rem 1.5rem 8rem}
 h1{font-size:1.9rem;line-height:1.22;font-weight:500;margin:0 0 .6rem}
 h2{font-size:1.28rem;font-weight:600;margin:3.4rem 0 .9rem}
 h3{font-size:1.05rem;font-weight:600;font-style:italic;margin:2.2rem 0 .6rem}
 .purpose{color:#5b574f;font-style:italic;margin:0 0 3rem}
 .atom,.problem{margin:1.7rem 0;padding:.1rem 0 .1rem 1.15rem;border-left:2px solid #c9c2b2}
 .check{margin:1.9rem 0;padding:.9rem 1.15rem;background:#f2efe7;border-radius:3px}
 .label{font:600 .68rem/1 ui-sans-serif,system-ui,sans-serif;letter-spacing:.09em;text-transform:uppercase;color:#7a7365;margin:.5rem 0 -.4rem}
 .label code{font:inherit;letter-spacing:0;text-transform:none;font-weight:400;color:#a59e8f;margin-left:.6em}
 .meta{font:.74rem/1.45 ui-sans-serif,system-ui,sans-serif;color:#8a8271;margin:.7rem 0 0}
 details{margin:.6rem 0 .3rem} summary{cursor:pointer;color:#6a5f45;font-size:.92rem}
 .ref{color:inherit;text-decoration:none;border-bottom:1px dotted #a59e8f}
 a.ref:hover{border-bottom-style:solid}
 .runin{font-style:italic;font-weight:600}
 .parthead{font-style:italic;font-weight:600;margin:1.1rem 0 -.3rem}
 ul.items{list-style:none;padding-left:0}
 ul.items > li > p{margin:.5rem 0}
 .pl{display:inline-block;min-width:1.9em}
 blockquote{margin:1rem 0 1rem 1rem;color:#3a3833}
 .katex{font-size:1.03em} .katex-display{margin:1.1rem 0;overflow-x:auto;overflow-y:hidden}
 .form{margin:.8rem 0}
 .form input[type=text],.form input[type=number],.form select{font:inherit;font-size:.95rem;padding:.15rem .35rem;border:1px solid #c9c2b2;border-radius:2px;background:#fffdf8;color:inherit}
 .form input[type=number]{width:4.2em}
 .form input[type=text]{width:100%;box-sizing:border-box}
 .form table{border-collapse:collapse;margin:.4rem 0}
 .form th,.form td{border-bottom:1px solid #ddd6c6;padding:.35rem .6rem;text-align:left;vertical-align:middle;font-weight:400}
 .form th{font-size:.9rem;color:#5b574f}
 .form label.opt{display:block;margin:.25rem 0;cursor:pointer}
 .keys{margin:.4rem 0}
 .keys button,.actions button{font:.9rem/1 ui-sans-serif,system-ui,sans-serif;padding:.38rem .7rem;margin:0 .3rem .3rem 0;border:1px solid #b9b19f;border-radius:2px;background:#fffdf8;color:#3a3833;cursor:pointer}
 .preview{min-height:1.6em;color:#3a3833;margin:.3rem 0}
 .step{padding:.35rem .6rem;margin:.35rem 0;border:1px solid transparent;border-left:2px solid #ddd6c6;cursor:pointer}
 .step:hover{border-left-color:#8a8271}
 .step.sel{border:1px solid #8a8271;background:#fffdf8}
 .step p{margin:.2rem 0}
 .verdict{font-weight:600;margin:.6rem 0 .2rem}
 .explanation{border-top:1px solid #ddd6c6;margin-top:.6rem;padding-top:.3rem}
 footer{margin-top:5rem;padding-top:1rem;border-top:1px solid #ddd6c6;font:.78rem/1.5 ui-sans-serif,system-ui,sans-serif;color:#8a8271}
</style></head><body><main id="page"></main>
<script src="https://cdn.jsdelivr.net/npm/marked@12.0.2/marked.min.js"></script>
<script src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script>
const DATA = __DATA__;
const tex = (t, display) => katex.renderToString(t, {displayMode: display, throwOnError: false});
const md = s => marked.parse(s).replace(/<p>\s*@@M(\d+)@@\s*<\/p>|@@M(\d+)@@/g, (_, a, b) => {
  const m = DATA.math[a ?? b];
  try { return tex(m.tex, m.display); } catch (e) { return m.tex; }
});
const inline = s => md(s).replace(/^\s*<p>([\s\S]*)<\/p>\s*$/, "$1");
const esc = s => String(s).replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"})[c]);
const label = (k, id) => `<p class="label">${k}${id ? `<code>${id}</code>` : ""}</p>`;

// Expression answers: see the normalisation documented in tools/render_development.py.
function norm(s) {
  return s.replace(/\$/g, "").replace(/\\[,;:! ]/g, "").replace(/\s+/g, "")
    .replace(/\\cap/g, "∩").replace(/\\cdot|·|\*/g, "")
    .replace(/⁻¹|\^\{-1\}|\^\(-1\)/g, "^-1").replace(/\\prime|[’′]/g, "'")
    .replace(/[{}_]/g, "");
}
const asTex = s => s.replace(/∩/g, "\\cap ").replace(/⁻¹/g, "^{-1}").replace(/′/g, "'");

function formHtml(c, n) {
  const f = c.form, nm = `c${n}`;
  if (f === "number") return `<input type="number" step="any" data-k="0">`;
  if (f === "table") return `<table><tr><th></th>${c.columns.map(h => `<th>${inline(h)}</th>`).join("")}</tr>` +
    c.rows.map((r, i) => `<tr><td>${inline(r.label)}</td>` +
      r.answers.map((_, j) => `<td><input type="number" step="1" data-k="${i}.${j}" aria-label="row ${i + 1}, column ${j + 1}"></td>`).join("") + `</tr>`).join("") + `</table>`;
  if (f === "expression") return `<input type="text" data-k="0" placeholder="${esc(c.placeholder)}" autocomplete="off" spellcheck="false">` +
    `<div class="keys">${c.keyboard.map(k => `<button type="button" data-key="${esc(k)}">${esc(k)}</button>`).join("")}</div><div class="preview"></div>`;
  if (f === "choice") return c.options.map((o, i) => `<label class="opt"><input type="${c.multiple ? "checkbox" : "radio"}" name="${nm}" value="${i}"> ${inline(o)}</label>`).join("");
  if (f === "blanks") return md(c.text).replace(/\{\{(\d+)\}\}/g, (_, k) =>
    `<select data-k="${k - 1}"><option value="">choose</option>${c.items[k - 1].options.map((o, i) => `<option value="${i}">${esc(o)}</option>`).join("")}</select>`);
  if (f === "match") return `<table>${c.left.map((l, i) => `<tr><td>${inline(l)}</td><td>&#8614;</td><td><select data-k="${i}"><option value="">choose</option>` +
    c.right.map((r, j) => `<option value="${j}">${esc(r)}</option>`).join("") + `</select></td></tr>`).join("")}</table>`;
  if (f === "locate") return c.steps.map(s => `<div class="step" data-step="${s.id}" role="button" tabindex="0" aria-pressed="false">${md(s.md)}</div>`).join("");
  if (f === "order") return `<ol>${c.items.map((x, i) => `<li><select data-k="${i}"><option value="">position</option>${c.items.map((_, j) => `<option value="${j}">${j + 1}</option>`).join("")}</select> ${inline(x)}</li>`).join("")}</ol>`;
  return "";
}

function mark(c, box) {
  const val = k => box.querySelector(`[data-k="${k}"]`)?.value ?? "";
  const f = c.form;
  if (f === "number") return val(0) !== "" && Number(val(0)) === Number(c.answer);
  if (f === "table") return c.rows.every((r, i) => r.answers.every((a, j) => val(`${i}.${j}`) !== "" && Number(val(`${i}.${j}`)) === a));
  if (f === "expression") { const v = norm(val(0)); return v !== "" && c.accept.some(a => norm(a) === v); }
  if (f === "choice") {
    const got = [...box.querySelectorAll("input:checked")].map(x => +x.value).sort();
    return JSON.stringify(got) === JSON.stringify([...c.answer].sort());
  }
  if (f === "blanks") return c.items.every((it, i) => val(i) !== "" && +val(i) === it.answer);
  if (f === "match") return c.answer.every((a, i) => val(i) !== "" && +val(i) === a);
  if (f === "locate") {
    const got = [...box.querySelectorAll(".step.sel")].map(x => x.dataset.step).sort();
    return JSON.stringify(got) === JSON.stringify([...c.answer].sort());
  }
  if (f === "order") return c.answer.every((a, i) => val(i) !== "" && +val(i) === a);
  return false;
}

function checkHtml(c, n) {
  const L = c.lean || {};
  const lean = L.status === "certified" ? `Lean certificate: <code>${esc(L.declaration)}</code>` : `No Lean certificate${L.reason ? ": " + esc(L.reason) : ""}`;
  return `<section class="check" id="${esc(c.id)}" data-n="${n}">${label("Check", c.id)}${md(c.question)}` +
    `<div class="form">${formHtml(c, n)}</div><div class="actions"><button type="button" class="go">Check answer</button></div>` +
    `<div class="result" hidden><p class="verdict"></p><div class="explanation">${md(c.explanation)}</div></div>` +
    `<p class="meta">About ${inline(c.about)} · capability: ${c.capability} · form: ${c.form} · ${lean}</p></section>`;
}

let out = `<h1>${DATA.title}</h1><p class="purpose">${DATA.purpose}</p>`;
const checks = [];
for (const b of DATA.blocks) {
  if (b.type === "prose") out += md(b.md);
  else if (b.type === "atom") out += `<section class="atom" id="${b.id}">${label(b.kind, b.id)}${md(b.md)}</section>`;
  else if (b.type === "problem") out += `<section class="problem" id="${b.id}">${label("Problem", b.id)}${md(b.md)}` +
    (b.solution ? `<details><summary>Solution</summary>${md(b.solution)}</details>` : "") + `</section>`;
  else { checks.push(b.check); out += checkHtml(b.check, checks.length - 1); }
}
out += `<footer>${DATA.id} · draft · framed passages are library atoms; shaded passages are checks written for this development</footer>`;
const page = document.getElementById("page");
page.innerHTML = out;
for (const pl of page.querySelectorAll(".pl")) pl.closest("ul")?.classList.add("items");

for (const box of page.querySelectorAll(".check")) {
  const c = checks[+box.dataset.n];
  const input = box.querySelector('input[type=text]');
  const preview = box.querySelector(".preview");
  const show = () => { if (preview) preview.innerHTML = input.value.trim() ? tex(asTex(input.value), false) : ""; };
  if (input) input.addEventListener("input", show);
  for (const k of box.querySelectorAll("[data-key]")) k.addEventListener("click", () => {
    const s = input.selectionStart ?? input.value.length, e = input.selectionEnd ?? s;
    input.value = input.value.slice(0, s) + k.dataset.key + input.value.slice(e);
    input.focus(); input.selectionStart = input.selectionEnd = s + k.dataset.key.length; show();
  });
  for (const st of box.querySelectorAll(".step")) {
    const toggle = () => { st.classList.toggle("sel"); st.setAttribute("aria-pressed", st.classList.contains("sel")); };
    st.addEventListener("click", e => { if (!e.target.closest("a")) toggle(); });
    st.addEventListener("keydown", e => { if (e.key === " " || e.key === "Enter") { e.preventDefault(); toggle(); } });
  }
  box.querySelector(".go").addEventListener("click", () => {
    const ok = mark(c, box);
    box.querySelector(".verdict").textContent = ok ? "Right." : "Not right. The explanation follows; you may change your answer and check again.";
    box.querySelector(".result").hidden = false;
    box.dataset.verdict = ok ? "right" : "wrong";
  });
}
</script></body></html>
"""


CDN_CSS = '<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">'
CDN_JS = ('<script src="https://cdn.jsdelivr.net/npm/marked@12.0.2/marked.min.js"></script>\n'
          '<script src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>')


def inline_assets(page, d):
    """Replace the CDN links by the files in d, fonts as data URIs (woff2 only)."""
    def font(m):
        data = base64.b64encode((d / "fonts" / m.group(1)).read_bytes()).decode()
        return f"src:url(data:font/woff2;base64,{data}) format(\"woff2\")"
    css = re.sub(r'src:url\(fonts/([^)]+\.woff2)\) format\("woff2"\)(?:,url\([^)]*\) format\("[a-z]+"\))*',
                 font, (d / "katex.min.css").read_text())
    js = "".join(f"<script>{(d / n).read_text().replace('</script', '<\\/script')}</script>\n"
                 for n in ("marked.min.js", "katex.min.js"))
    return page.replace(CDN_CSS, f"<style>{css}</style>").replace(CDN_JS, js)


def main():
    args = sys.argv[1:]
    assets = None
    if "--assets" in args:
        i = args.index("--assets")
        assets = pathlib.Path(args[i + 1])
        del args[i:i + 2]
    src = pathlib.Path(args[0])
    out = pathlib.Path(args[1]) if len(args) > 1 else src.with_suffix(".html")
    lib = Library()
    meta, blocks = parse(src, lib)
    store = []

    def P(md):
        return protect(lib.refs(md), store)

    data = {"id": meta["id"], "title": html.escape(meta["title"]), "purpose": html.escape(meta["purpose"]),
            "math": store, "blocks": []}
    for b in blocks:
        if b["type"] == "prose":
            data["blocks"].append({"type": "prose", "md": P(b["md"])})
        elif b["type"] == "atom":
            data["blocks"].append({**b, "md": P(shape(b["md"]))})
        elif b["type"] == "problem":
            data["blocks"].append({**b, "md": P(shape(b["md"])),
                                   "solution": P(shape(b["solution"])) if b["solution"] else None})
        else:
            data["blocks"].append({"type": "check", "check": check_data(b["check"], lib, P)})
    page = PAGE.replace("__TITLE__", html.escape(meta["title"])).replace("__DATA__", json.dumps(data).replace("</", "<\\/"))
    if assets:
        page = inline_assets(page, assets)
    out.write_text(page)
    shown = [b["id"] for b in blocks if b.get("id")]
    print(f"{out}: {len(blocks)} blocks, {len(shown)} from the library, {sum(b['type'] == 'check' for b in blocks)} checks")


if __name__ == "__main__":
    main()
