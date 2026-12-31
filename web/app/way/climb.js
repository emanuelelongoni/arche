// The way to a goal as a mountain of paper: a terrace for every step up, on each terrace a small tree for a chapter with
// a leaf for every text, and footpaths from what a chapter rests on to the chapter. Only the drawing: tree.js knows the reader.
import { Way } from "./way.js";
import { Terrain } from "./terrain.js";

const f = (x) => +x.toFixed(1);
const mix = (a, b, t) => a.map((v, i) => v + (b[i] - v) * t);
const rgb = (c) => `rgb(${c.map(Math.round).join(" ")})`;
const PAPER = "#fffdf2";
/** The colours of the country, from the shore to the snow. */
const land = (t) => {
  const l = Terrain.style.land,
    i = Math.max(1, l.findIndex((x) => x[0] >= t)),
    [a, A] = l[i - 1],
    [b, B] = l[i];
  return mix(A, B, Math.min(1, (t - a) / (b - a)));
};
const leaf = (x, y, a, L, [A, B]) => {
  const w = L * 0.3;
  return `<g transform="translate(${f(x)} ${f(y)}) rotate(${f(a)})"><path d="M0 0C${f(-w)} ${f(-L * 0.16)} ${f(-w * 1.1)} ${f(-L * 0.62)} 0 ${f(-L)}Z" fill="${A}"/><path d="M0 0C${f(w)} ${f(-L * 0.16)} ${f(w * 1.1)} ${f(-L * 0.62)} 0 ${f(-L)}Z" fill="${B}"/></g>`;
};
const pole = (x, y, h, cloth) =>
  `<path d="M${f(x)} ${f(y)}v${-h}" stroke="${PAPER}" stroke-width="5.4" stroke-linecap="round"/><path d="M${f(x)} ${f(y)}v${-h}" stroke="#3b2a1c" stroke-width="2.2" stroke-linecap="round"/>${cloth}`;
/** A flag to the right of its pole, or to the left. */
const flag = (x, y, h, colour, left) =>
  pole(x, y, h, `<path class="cloth${left ? " cloth--left" : ""}" d="M${f(x)} ${f(y - h)}q${left ? "-12 -3 -27 7q14 5 27 9" : "16 -4 36 8q-18 7 -36 11"}z" fill="${colour}" stroke="${PAPER}" stroke-width="1.6"/>`);
const cloud = (x, y, w) =>
  `<g class="cloud" opacity=".85"><rect x="${f(x - w)}" y="${f(y)}" width="${f(w * 2)}" height="${f(w * 0.26)}" rx="${f(w * 0.13)}"/><rect x="${f(x - w * 0.6)}" y="${f(y - w * 0.2)}" width="${f(w)}" height="${f(w * 0.4)}" rx="${f(w * 0.2)}"/><rect x="${f(x - w * 0.1)}" y="${f(y - w * 0.34)}" width="${f(w * 0.6)}" height="${f(w * 0.5)}" rx="${f(w * 0.25)}"/></g>`;

/**
 * stages: [{ leaves: ["has" | "now" | ""], done, now, size: length of the name, goal: colour of its flag or null }].
 * Returns the picture and where each stage stands: { width, height, svg, at: [[x, foot]], cell, over: height above the foot }.
 */
export function climb(stages, needs, { width: W, compact = false, summit = false }) {
  const slim = W < 700,
    row = slim ? 132 : 138,
    cell = slim ? Math.min(112, (W - 16) / 3) : 150,
    letters = slim ? 14 : 21;
  const L = Way.layout(needs, { w: cell, h: 60, gap: slim ? 2 : 14, row, most: slim ? 3 : 5, thin: slim ? 3 : 10 });
  const top = Math.max(...L.lv),
    sky = compact ? 74 : slim ? 190 : 230,
    shore = compact ? 110 : slim ? 150 : 170,
    H = sky + top * row + 60 + shore,
    room = Math.min(W - (slim ? 10 : 80), 960),
    k = Math.min(1, room / L.width),
    cx = W / 2;
  const X = (x) => cx + (x - L.width / 2) * k,
    Y = (l) => sky + (top - l) * row + 60;
  // In a large poset the ways that only pass by take much room. The chapters keep the width of their names all the same.
  const side = cell / 2 + (slim ? 3 : 30),
    x = L.at.map(([v]) => X(v));
  for (let l = 0; l <= top; l++) {
    const on = x.flatMap((_, i) => (L.lv[i] === l ? [i] : [])).sort((a, b) => x[a] - x[b]);
    for (let t = 0; t < 60; t++) {
      on.forEach((i) => (x[i] = Math.min(W - side, Math.max(side, x[i]))));
      for (let j = 1; j < on.length; j++) {
        const lack = cell - (x[on[j]] - x[on[j - 1]]);
        if (lack > 0.2) ((x[on[j]] += lack / 2), (x[on[j - 1]] -= lack / 2));
      }
    }
  }
  // How far each terrace has to reach.
  const wide = Array.from({ length: top + 1 }, () => 40);
  x.forEach((v, i) => (wide[L.lv[i]] = Math.max(wide[L.lv[i]], Math.abs(v - cx) + cell * 0.62)));
  for (let l = top - 1; l >= 0; l--) wide[l] = Math.max(wide[l], wide[l + 1] + (slim ? 7 : 20));
  /** The edge of terrace l at x: nearly level where the trees stand, then down to the sea. */
  const edge = (l, x) => {
    const out = Math.max(0, Math.abs(x - cx) - wide[l]),
      u = Math.min(1.4, Math.abs(x - cx) / wide[l]);
    return Y(l) - 6 + u * u * (slim ? 9 : 30) + out * out * (slim ? 0.03 : 0.007) + out * 0.5 + Math.sin(x / (slim ? 41 : 83) + l * 1.9) * (slim ? 5 : 9) + Math.sin(x / 23 + l) * 1.6;
  };
  const at = x.map((v, i) => [v, edge(L.lv[i], v) + 19]);
  const tall = (s) => (s.leaves.length ? 26 + Math.min(8, s.leaves.length) * 6.5 : 52),
    lines = stages.map((s) => Math.min(3, Math.ceil(s.size / letters)));

  let g = compact ? "" : slim ? cloud(52, 120, 40) + cloud(W - 34, 64, 48) : cloud(W * 0.14, 120, 80) + cloud(W * 0.86, 190, 100) + cloud(W * 0.8, 60, 50);
  for (let l = top; l >= 0; l--)
    for (const e of [1, 0]) {
      const t = Math.min(1, (l + e / 2) / Math.max(1, top)),
        c = land(0.04 + 0.96 * (top < 3 ? t * 0.5 : t)),
        up = e ? -row * 0.46 - 4 : 0,
        p = [];
      for (let x = -10; x <= W + 10; x += slim ? 12 : 20) p.push(`${x} ${f(edge(l, x) + up + (e ? Math.sin(x / 57 + l * 3) * 6 : 0) + 14)}`);
      const d = `M${p.join("L")}`,
        foot = `L${W + 10} ${H + 40}L-10 ${H + 40}Z`;
      g += `<path d="${d}${foot}" fill="#26402f" opacity=".13" transform="translate(0 -9)"/><path d="${d}${foot}" fill="${rgb(mix(c, [84, 100, 60], 0.36))}"/><path d="${d}${foot}" fill="${rgb(c)}" transform="translate(0 6)"/><path d="${d}" fill="none" stroke="${rgb(mix(c, [255, 255, 244], 0.75))}" stroke-width="1.6"/>`;
    }
  ["#fbf3d6", "#cfe8d6", "#aed7cf", "#8ec4c1"].forEach((c, j) => {
    const p = [];
    for (let x = -10; x <= W + 10; x += 16) p.push(`${x} ${f(H - 84 + j * 22 + Math.sin(x / (62 + j * 9) + j * 1.7) * 6)}`);
    g += `<path d="M${p.join("L")}L${W + 10} ${H}L-10 ${H}Z" fill="${c}"/>`;
  });

  let under = "",
    over = "";
  L.lines.forEach(({ from, to, pts }) => {
    const [a, b] = [at[from], at[to]],
      [A, B] = [stages[from], stages[to]];
    const p = pts.map(([x], i) =>
      i === 0 ? [a[0], a[1] - tall(A) - 14] : i === pts.length - 1 ? [b[0], b[1] + 8 + lines[to] * 17] : [X(x), Y(L.lv[from] + i) - 20],
    );
    const d = Way.curve(p),
      gold = A.done && (B.done || B.now);
    const far = !gold && stages.length > 24 && pts.length > 4;
    if (!far) under += `<path d="${d}" stroke="#2c4030" opacity=".2" stroke-width="${gold ? 8 : 4.4}" transform="translate(1.5 2.5)"/>`;
    over += `<path data-e="${from}-${to}" ${far ? 'class="far" ' : ""}d="${d}" stroke="${PAPER}" stroke-width="${gold ? 7.4 : 3.2}"/>`;
    if (gold) over += `<path d="${d}" stroke="#dd8420" stroke-width="3.8" ${B.done ? "" : 'stroke-dasharray=".1 8"'}/>`;
  });
  g += `<g class="ways">${under}${over}</g>`;

  stages.forEach((s, i) => {
    const [x, y] = at[i],
      n = s.leaves.length,
      h = tall(s),
      lean = Math.sin(i * 1.7) * 5;
    let t = `<ellipse cx="${f(x + 9)}" cy="${f(y + 2)}" rx="19" ry="4.4" fill="#1f3a34" opacity=".2"/>`;
    if (n) {
      t += `<circle cx="${f(x)}" cy="${f(y)}" r="4" fill="${PAPER}"/><path d="M${f(x - 1.7)} ${f(y)}Q${f(x)} ${f(y - h / 2)} ${f(x + lean)} ${f(y - h)}Q${f(x + 2)} ${f(y - h / 2)} ${f(x + 1.9)} ${f(y)}Z" fill="#4d4a2f"/>`;
      s.leaves.forEach((what, j) => {
        const last = j === n - 1,
          u = last ? 1 : 0.42 + (0.5 * j) / Math.max(1, n - 1),
          side = last ? 0 : j % 2 ? 1 : -1;
        t += leaf(x + lean * u, y - h * u, side * 54 + lean, (slim ? 19 : 21) * (last ? 1.15 : 1), { now: ["#fff4d8", "#ffe2a4"], has: ["#f0ac46", "#d07c20"] }[what] ?? ["#5f9a5b", "#33734c"]);
      });
    }
    if (s.goal) t += flag(n ? x + 20 : x, y + 2, 58, s.goal);
    if (s.now) t += flag(x - 20, y + 3, 63, "#e07a1f", true);
    g += `<g class="grown" data-i="${i}">${t}</g>`;
  });
  if (summit) g += flag(cx, edge(top, cx) - row * 0.46 + 10, 58, "#1b3a2b");
  // The light of the hour lies over the mountain like a glass. The names are not under it.
  const rim = [];
  for (let x = -10; x <= W + 10; x += slim ? 12 : 20)
    rim.push(`${x} ${f(Math.min(...Array.from({ length: top + 1 }, (_, l) => edge(l, x) - row * 0.46 - 4 + Math.sin(x / 57 + l * 3) * 6 + 13)))}`);
  g += `<path class="wash" d="M${rim.join("L")}L${W + 10} ${H}L-10 ${H}Z"/>`;
  return { width: W, height: Math.round(H), svg: g, at, cell, over: 70 };
}
