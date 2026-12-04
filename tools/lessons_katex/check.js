// Render formulas with KaTeX for tools/check_lessons.py.
//
// Reads a JSON array of {id, tex, display} on stdin and prints a JSON array of
// {id, error}, with error null when the formula renders.
"use strict";

const katex = require("katex");

let input = "";
process.stdin.setEncoding("utf8");
process.stdin.on("data", (chunk) => { input += chunk; });
process.stdin.on("end", () => {
  const items = JSON.parse(input || "[]");
  const out = items.map(({ id, tex, display }) => {
    try {
      katex.renderToString(tex, { throwOnError: true, strict: false, displayMode: !!display });
      return { id, error: null };
    } catch (e) {
      return { id, error: String(e && e.message ? e.message : e) };
    }
  });
  process.stdout.write(JSON.stringify(out));
});
