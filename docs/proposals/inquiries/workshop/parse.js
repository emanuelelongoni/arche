// Reads the text of an inquiry: its head, its chapters, and the blocks of a chapter. No page is needed, so the check and the build use it too.

/** Round quotation marks outside formulas (a mark straight after a formula closes), and a stop after a formula goes into it, so that no line begins with it. */
const set = (text) =>
  text
    .split(/(\$\$[\s\S]*?\$\$|\$[^$]*\$)/)
    .map((t, i) => (i % 2 ? t : t.replace(i ? /([\s(])"/g : /(^|[\s(])"/g, "$1“").replace(/"/g, "”").replace(/'/g, "’")))
    .join("")
    .replace(/(\$\$[\s\S]*?\$\$)|\$([^$]+)\$([.,;:?])/g, (all, block, t, stop) => (block ? all : `$${t}\\mathord{${stop}}$`));

export function parse(source) {
  const text = set(source);
  const [head, ...chapters] = text.split(/^# /m);
  const meta = Object.fromEntries([...head.matchAll(/^(\w+): (.*)$/gm)].map(([, k, v]) => [k, v]));
  return {
    ...meta,
    chapters: chapters.map((c) => {
      const [title, ask, ...rest] = c.split("\n");
      return { title, ask: ask.replace(/^@ /, ""), body: rest.join("\n") };
    }),
  };
}

/** The blocks of a chapter, in order: { kind, arg, parts } or { kind: "text", text }. */
export function blocks(body) {
  const all = [];
  let text = [];
  let open = null;
  const flush = () => {
    if (text.join("").trim()) all.push({ kind: "text", text: text.join("\n") });
    text = [];
  };
  for (const line of body.split("\n")) {
    const start = line.match(/^:::(\w+) ?(.*)$/);
    if (start) {
      flush();
      open = { kind: start[1], arg: start[2], parts: [{ label: "", text: "" }] };
    } else if (line === ":::") {
      all.push(open);
      open = null;
    } else if (open && line.startsWith("+++ ")) open.parts.push({ label: line.slice(4), text: "" });
    else if (open) open.parts[open.parts.length - 1].text += `${line}\n`;
    else if (line.startsWith("## ")) {
      flush();
      all.push({ kind: "h2", text: line.slice(3) });
    } else text.push(line);
  }
  flush();
  return all;
}
