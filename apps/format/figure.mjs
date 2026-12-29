// A figure as a list of shapes with everything decided, so that an app only has to draw them.
// The names of the colours are those of design/tokens.css; each app has its own list of them.
const ROLE = {
  a: { fill: "canopy" },
  m: { fill: "canopy" },
  b: { fill: "moss" },
  c: { fill: "air", stroke: "sage", width: 1.3 },
  wash: { fill: "moss-soft" },
  l: { stroke: "sage", width: 1.1, round: true },
  h: { stroke: "rule-strong", width: 1 },
  x: { stroke: "miss", width: 1.3 },
  body: { fill: "proofs", stroke: "sage", width: 1.1, evenodd: true },
  line: { stroke: "moss", width: 0.7 },
};
const num = (v, d = 0) => (v === undefined || v === "" ? d : Number.parseFloat(v));

/** A path in absolute M, L, C, Q and Z only. */
export function pathOf(d) {
  const t = d.match(/[a-zA-Z]|-?(?:\d+\.?\d*|\.\d+)(?:e[-+]?\d+)?/g) ?? [];
  const out = [];
  let [i, x, y, x0, y0, cmd] = [0, 0, 0, 0, 0, ""];
  const n = () => Number(t[i++]);
  const put = (...a) => out.push(a[0], ...a.slice(1).map((v) => Math.round(v * 100) / 100));
  while (i < t.length) {
    if (/[a-zA-Z]/.test(t[i])) cmd = t[i++];
    const rel = cmd === cmd.toLowerCase();
    const [dx, dy] = rel ? [x, y] : [0, 0];
    switch (cmd.toUpperCase()) {
      case "M":
        [x, y] = [n() + dx, n() + dy];
        [x0, y0] = [x, y];
        put("M", x, y);
        cmd = rel ? "l" : "L";
        break;
      case "L":
        [x, y] = [n() + dx, n() + dy];
        put("L", x, y);
        break;
      case "H":
        x = n() + dx;
        put("L", x, y);
        break;
      case "V":
        y = n() + dy;
        put("L", x, y);
        break;
      case "C": {
        const p = [n() + dx, n() + dy, n() + dx, n() + dy, n() + dx, n() + dy];
        put("C", ...p);
        [x, y] = p.slice(4);
        break;
      }
      case "Q": {
        const p = [n() + dx, n() + dy, n() + dx, n() + dy];
        put("Q", ...p);
        [x, y] = p.slice(2);
        break;
      }
      case "Z":
        put("Z");
        [x, y] = [x0, y0];
        break;
      default:
        throw new Error(`the command ${cmd} of a path is not drawn yet`);
    }
  }
  return out;
}

export function figureOf(svg) {
  const [, , width, height] = svg.attrs.viewBox.split(/\s+/).map(Number);
  const shapes = [];
  const walk = (n, style) => {
    if (n.name === "#text") return;
    const a = n.attrs;
    const css = Object.fromEntries((a.style ?? "").split(";").filter(Boolean).map((s) => s.split(":").map((p) => p.trim())));
    const role = Object.assign({}, style, ...(a.class ?? "").split(" ").map((c) => ROLE[c] ?? {}));
    const dash = a["stroke-dasharray"] && { dash: a["stroke-dasharray"].split(/[\s,]+/).map(Number) };
    if (n.name === "path") shapes.push({ path: pathOf(a.d), ...role, ...dash });
    else if (n.name === "circle") shapes.push({ oval: [num(a.cx), num(a.cy), num(a.r), num(a.r)], ...role });
    else if (n.name === "ellipse") shapes.push({ oval: [num(a.cx), num(a.cy), num(a.rx), num(a.ry)], ...role });
    else if (n.name === "rect") shapes.push({ rect: [num(a.x), num(a.y), num(a.width), num(a.height)], ...role });
    else if (n.name === "text") {
      const italic = (a.class ?? "").split(" ").includes("i");
      const say = (m) => (m.name === "#text" ? m.text : m.children.map(say).join(""));
      shapes.push({ text: say(n), at: [num(a.x), num(a.y)], size: num(css["font-size"], italic ? 14.5 : 13), align: a["text-anchor"] ?? "start", ...(italic ? { italic } : {}), fill: "ink-3" });
    } else throw new Error(`no shape in the file for <${n.name}>`);
  };
  svg.children.forEach((c) => walk(c, {}));
  return { type: "figure", width, height, shapes };
}
