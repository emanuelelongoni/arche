// The site's HTML as a tree. It is well formed, since the site makes it, so this needs no parser for the web at large.
const VOID = new Set(["br", "img", "hr", "input", "path", "circle", "ellipse", "rect", "line"]);
const NAMED = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'", nbsp: "\u00a0" };
export const unescape = (s) => s.replace(/&(?:#(\d+)|#x([\da-f]+)|(\w+));/gi, (w, d, x, n) => (d ? String.fromCodePoint(d) : x ? String.fromCodePoint(parseInt(x, 16)) : (NAMED[n] ?? w)));

export function parseHtml(html) {
  const root = { name: "", attrs: {}, children: [] };
  const open = [root];
  for (const m of html.matchAll(/<!--[\s\S]*?-->|<\/([\w-]+)\s*>|<([\w-]+)((?:\s+[\w:-]+(?:="[^"]*"|='[^']*')?)*)\s*(\/?)>|([^<]+)/g)) {
    const [, end, name, attrs, shut, text] = m;
    if (text !== undefined) open.at(-1).children.push({ name: "#text", text: unescape(text) });
    else if (name) {
      const n = { name, attrs: Object.fromEntries([...attrs.matchAll(/([\w:-]+)(?:=(?:"([^"]*)"|'([^']*)'))?/g)].map((a) => [a[1], unescape(a[2] ?? a[3] ?? "")])), children: [] };
      open.at(-1).children.push(n);
      if (!shut && !VOID.has(name)) open.push(n);
    } else if (end && !VOID.has(end)) {
      if (open.at(-1).name !== end) throw new Error(`</${end}> closes <${open.at(-1).name}>`);
      open.pop();
    }
  }
  if (open.length > 1) throw new Error(`<${open.at(-1).name}> is never closed`);
  return root.children;
}
