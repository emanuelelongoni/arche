#!/usr/bin/env python3
"""Render a development to one HTML file for reading. Stage 1 trial tool.

    python3 tools/render_development.py library/developments/<id>.md [out.html]

A development is Markdown with YAML front matter and line directives:

    ::atom <id>             show the atom's body, verbatim, from the library
    ::problem <id>          show a problem; its solution atom is folded away
    ::check / ::answer / ::end   a quick question written for this development

Atom bodies are never edited here: the trial is whether they stand on a page
they were not written for. Unknown IDs are errors. The page loads marked and
KaTeX from a CDN, so it needs a network connection to typeset.
"""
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


def catalogue():
    return {p.stem: p for p in (ROOT / "library/atoms").glob("*/*.yaml")}


def load(cat, atom_id):
    if atom_id not in cat:
        sys.exit(f"unknown atom: {atom_id}")
    return yaml.safe_load(cat[atom_id].read_text())


def parse(text, cat):
    """Return (front matter, blocks). A block is (type, id or None, markdown, extra)."""
    _, fm, body = text.split("---\n", 2)
    meta = yaml.safe_load(fm)
    for a in meta.get("assumes", []):
        load(cat, a["atom"])
    blocks, prose, lines, i = [], [], body.split("\n"), 0

    def flush():
        if "".join(prose).strip():
            blocks.append(("prose", None, "\n".join(prose), None))
        prose.clear()

    while i < len(lines):
        line = lines[i]
        if line.startswith("::atom "):
            flush()
            a = load(cat, line.split()[1])
            blocks.append(("atom", a["id"], a["body"], KIND.get(a["kind"], a["kind"])))
        elif line.startswith("::problem "):
            flush()
            a = load(cat, line.split()[1])
            sol = cat.get(a["id"] + ".solution")
            blocks.append(("problem", a["id"], a["body"], yaml.safe_load(sol.read_text())["body"] if sol else None))
        elif line.strip() == "::check":
            flush()
            q, ans, cur = [], [], None
            i += 1
            cur = q
            while lines[i].strip() != "::end":
                if lines[i].strip() == "::answer":
                    cur = ans
                else:
                    cur.append(lines[i])
                i += 1
            blocks.append(("check", None, "\n".join(q), "\n".join(ans)))
        else:
            prose.append(line)
        i += 1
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
    md = MATH.sub(sub, md)
    return re.sub(r"\[\[([^\]]+)\]\]", lambda m: f'<span class="ref">{html.escape(m.group(1))}</span>', md)


PAGE = """<!doctype html>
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
 details{margin:.6rem 0 .3rem} summary{cursor:pointer;color:#6a5f45;font-size:.92rem}
 .ref{font:.74rem ui-monospace,Menlo,monospace;color:#8a8271}
 .ref::before{content:"\\2192\\00a0"}
 blockquote{margin:1rem 0 1rem 1rem;color:#3a3833}
 .katex{font-size:1.03em} .katex-display{margin:1.1rem 0;overflow-x:auto;overflow-y:hidden}
 footer{margin-top:5rem;padding-top:1rem;border-top:1px solid #ddd6c6;font:.78rem/1.5 ui-sans-serif,system-ui,sans-serif;color:#8a8271}
</style></head><body><main id="page"></main>
<script src="https://cdn.jsdelivr.net/npm/marked@12.0.2/marked.min.js"></script>
<script src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script>
const DATA = __DATA__;
const md = s => marked.parse(s).replace(/<p>\\s*@@M(\\d+)@@\\s*<\\/p>|@@M(\\d+)@@/g, (_, a, b) => {
  const m = DATA.math[a ?? b];
  try { return katex.renderToString(m.tex, {displayMode: m.display, throwOnError: false}); } catch (e) { return m.tex; }
});
const label = (k, id) => `<p class="label">${k}${id ? `<code>${id}</code>` : ""}</p>`;
let out = `<h1>${DATA.title}</h1><p class="purpose">${DATA.purpose}</p>`;
for (const b of DATA.blocks) {
  if (b.type === "prose") out += md(b.md);
  else if (b.type === "atom") out += `<section class="atom">${label(b.extra, b.id)}${md(b.md)}</section>`;
  else if (b.type === "problem") out += `<section class="problem">${label("Problem", b.id)}${md(b.md)}` +
    (b.extra ? `<details><summary>Solution</summary>${md(b.extra)}</details>` : "") + `</section>`;
  else out += `<section class="check">${label("Check")}${md(b.md)}<details><summary>Answer</summary>${md(b.extra)}</details></section>`;
}
out += `<footer>${DATA.id} · draft · framed passages are library atoms, shown verbatim</footer>`;
document.getElementById("page").innerHTML = out;
</script></body></html>
"""


def main():
    src = pathlib.Path(sys.argv[1])
    out = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else src.with_suffix(".html")
    meta, blocks = parse(src.read_text(), catalogue())
    store = []
    data = {"id": meta["id"], "title": html.escape(meta["title"]), "purpose": html.escape(meta["purpose"]), "math": store,
            "blocks": [{"type": t, "id": i, "md": protect(m, store), "extra": protect(x, store) if t in ("problem", "check") and x else x}
                       for t, i, m, x in blocks]}
    page = PAGE.replace("__TITLE__", html.escape(meta["title"])).replace("__DATA__", json.dumps(data).replace("</", "<\\/"))
    out.write_text(page)
    atoms = [b[1] for b in blocks if b[1]]
    print(f"{out}: {len(blocks)} blocks, {len(atoms)} from the library, {sum(b[0] == 'check' for b in blocks)} checks")


if __name__ == "__main__":
    main()
