// The way to a goal as a poset: a card for every stage, what rests on nothing at the foot, and a line from each stage
// to those that rest on it. A line is as thick at each end as much rests on that end, so the lines join to stems. Only
// a line that runs on between other cards is thin all the way.
// Only the drawing: tree.js knows the reader, and style.css has the colours.
import { Way } from "./way.js";

const f = (x) => +x.toFixed(1);
let made = 0;

/** Points along the curve that Way.curve draws, each with its direction. */
const along = (pts, most = 24) =>
  pts.slice(1).flatMap(([x1, y1], i) => {
    const [x0, y0] = pts[i],
      m = (y0 + y1) / 2,
      n = Math.abs(x1 - x0) < 2 ? 2 : most;
    return Array.from({ length: n + (i ? 0 : 1) }, (_, j) => {
      // More points near the ends, where the curve turns.
      const t = (1 - Math.cos((Math.PI * (j + (i ? 1 : 0))) / n)) / 2,
        u = 1 - t;
      return [
        u * u * u * x0 +
          3 * u * u * t * x0 +
          3 * u * t * t * x1 +
          t * t * t * x1,
        u * u * u * y0 + 3 * u * u * t * m + 3 * u * t * t * m + t * t * t * y1,
        6 * u * t * (x1 - x0),
        3 * u * u * (m - y0) + 3 * t * t * (y1 - m),
      ];
    });
  });
/** The places on p where it crosses q. */
const crossings = (p, q) => {
  const out = [],
    side = (a, b, c) =>
      (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  if (p.at(-1)[1] > q[0][1] || q.at(-1)[1] > p[0][1]) return out;
  for (let i = 1; i < p.length; i++)
    for (let j = 1; j < q.length; j++) {
      const [a, b, c, d] = [p[i - 1], p[i], q[j - 1], q[j]];
      if (
        side(a, b, c) * side(a, b, d) < 0 &&
        side(c, d, a) * side(c, d, b) < 0
      )
        out.push(i);
    }
  return out;
};
/** A ribbon round these points, a wide at the foot and b wide at the top. */
const ribbon = (p, a, b) => {
  const one = [],
    other = [];
  p.forEach(([x, y, dx, dy], i) => {
    const w = (a + ((b - a) * i) / (p.length - 1)) / 2,
      l = Math.hypot(dx, dy) || 1;
    one.push(`${f(x + (dy / l) * w)} ${f(y - (dx / l) * w)}`);
    other.push(`${f(x - (dy / l) * w)} ${f(y + (dx / l) * w)}`);
  });
  return `M${one.join("L")}L${other.reverse().join("L")}Z`;
};

/** How wide a card is in a window of this width. */
export const width = (W) =>
  W < 700 ? Math.min(118, Math.floor((W - 36) / 3)) : 152;

/**
 * stages: [{ lines: how many the name takes in a card so wide, leaves: how many, more: how many other lines the card has,
 * goal, done, now }].
 * A line that passes other rows runs through the spaces between their cards, never behind one. In a large poset such a line
 * has the class far and is only seen when a stage that it leaves or reaches is chosen; three dots stand for it there.
 * Returns { width, height, svg, at: [[x, middle]], wide: [width], tall: [height] }.
 */
export function poset(stages, needs, { width: W, compact = false }) {
  const slim = W < 700,
    pad = compact ? 14 : slim ? 22 : 34,
    gap = slim ? 10 : 22,
    cell = width(W),
    many = (w) => Math.max(1, Math.floor((w - 20) / 10));
  const large = stages.length > 14 || slim;
  const most = slim
    ? 3
    : Math.max(3, Math.min(6, Math.floor((W - 60) / (cell + gap + 24))));
  const L = Way.layout(needs, {
    w: cell,
    h: 60,
    gap,
    row: 100,
    most,
    thin: large ? -gap : 14,
  });
  const top = Math.max(...L.lv),
    room = Math.min(W - (slim ? 8 : 60), 1160),
    k = Math.min(1, room / L.width),
    X = (x) => W / 2 + (x - L.width / 2) * k;
  // In a large poset the lines that only pass by take much room. The cards keep their width all the same.
  const side = cell / 2 + (slim ? 5 : 30),
    x = L.at.map(([v]) => X(v)),
    rows = Array.from({ length: top + 1 }, (_, l) =>
      x.flatMap((_, i) => (L.lv[i] === l ? [i] : [])),
    );
  for (const row of rows) {
    const on = row.sort((a, b) => x[a] - x[b]);
    for (let t = 0; t < 80; t++) {
      on.forEach((i) => (x[i] = Math.min(W - side, Math.max(side, x[i]))));
      for (let j = 1; j < on.length; j++) {
        const lack = cell + gap - (x[on[j]] - x[on[j - 1]]);
        if (lack > 0.2) ((x[on[j]] += lack / 2), (x[on[j - 1]] -= lack / 2));
      }
    }
  }
  const shift = (W - Math.min(...x) - Math.max(...x)) / 2;
  x.forEach((v, i) => (x[i] = v + shift));
  // A goal that hangs alone has room for a long name.
  const wide = stages.map((s, i) =>
    s.goal && rows[L.lv[i]].length === 1 ? Math.min(W - 24, 330) : cell,
  );
  stages.forEach(
    (s, i) =>
      s.goal &&
      wide[i] > cell &&
      (x[i] = Math.min(W - 8 - wide[i] / 2, Math.max(8 + wide[i] / 2, x[i]))),
  );
  const tall = stages.map(
    (s, i) =>
      22 +
      s.lines(wide[i]) * (s.goal ? 21 : 19) +
      (s.leaves ? 5 + 13 * Math.ceil(s.leaves / many(wide[i])) : 0) +
      (s.more ?? 0) * 16,
  );
  // Each row is as high as its highest card.
  const high = rows.map((r) => Math.max(40, ...r.map((i) => tall[i]))),
    air = compact ? 34 : slim ? 42 : 56,
    mid = [];
  let y = pad;
  for (let l = top; l >= 0; l--)
    ((mid[l] = y + high[l] / 2), (y += high[l] + air));
  const H = y - air + pad;
  const at = x.map((v, i) => [v, mid[L.lv[i]]]);

  // How much rests on a stage, directly or not.
  const over = needs.map(() => []);
  needs.forEach((l, i) => l.forEach((j) => over[j].push(i)));
  const held = needs.map((_, k) => {
    const seen = new Set(),
      go = (j) => over[j].forEach((i) => !seen.has(i) && (seen.add(i), go(i)));
    go(k);
    return seen.size;
  });
  const thick = (i) =>
    (slim ? 1.5 : 1.7) + Math.sqrt(held[i]) * (slim ? 0.62 : 0.86);

  /** How thick a line may be that runs between cards. */
  const slip = slim ? 2.2 : 3;
  /** The free place in a row that is nearest to x. Lines that share a narrow one run beside one another, and only lines
   * from the same stage run as one, as far as there is room: on a phone two lanes fit, and a third line shares one. What a
   * stage rests on is therefore also said in words ("Rests on"). */
  const lanes = new Map();
  const through = (l, want, from, to) => {
    const m = slim ? 2 : 3,
      ends = rows[l].map((i) => [x[i] - wide[i] / 2, x[i] + wide[i] / 2]);
    const free = [
      [m, ends[0][0] - m],
      ...ends.slice(1).map(([a], i) => [ends[i][1] + m, a - m]),
      [ends.at(-1)[1] + m, W - m],
    ].filter(([a, b]) => b >= a);
    const near = ([a, b]) => Math.min(b, Math.max(a, want));
    const [a, b] = free.reduce((p, q) =>
      Math.abs(near(q) - want) < Math.abs(near(p) - want) ? q : p,
    );
    const step = slip + 1.2,
      n = Math.floor((b - a) / step) + 1,
      key = `${l} ${a}`;
    if (!lanes.has(key))
      lanes.set(
        key,
        Array.from({ length: n }, () => []),
      );
    const all = lanes.get(key),
      place = (c) => (a + b) / 2 + (c - (n - 1) / 2) * step,
      cost = (c) => {
        const others = all[c].filter((w) => w.from !== from);
        return (
          others.filter((w) => w.to !== to).length * 1e4 +
          others.length * 1e3 +
          Math.abs(place(c) - want)
        );
      };
    let c = 0;
    for (let i = 1; i < n; i++) if (cost(i) < cost(c)) c = i;
    all[c].push({ from, to });
    return place(c);
  };
  const ways = L.lines.map(({ from, to }) => {
    const [lo, hi] = [L.lv[from], L.lv[to]],
      long = hi - lo > 1,
      p = [[x[from], at[from][1] - tall[from] / 2 + 5]];
    let v = x[from];
    // Beside a much higher neighbour a line goes straight on until it has passed it.
    if (high[lo] - tall[from] > 20) p.push([v, mid[lo] - high[lo] / 2]);
    for (let l = lo + 1; l < hi; l++) {
      v = through(l, v + (x[to] - v) / (hi - l + 1), from, to);
      p.push([v, mid[l] + high[l] / 2 + 2], [v, mid[l] - high[l] / 2 - 2]);
    }
    if (high[hi] - tall[to] > 20) p.push([x[to], mid[hi] + high[hi] / 2]);
    p.push([x[to], at[to][1] + tall[to] / 2 - 5]);
    const most = long ? slip : 99,
      a = Math.min(most, thick(from));
    return {
      from,
      to,
      walked: stages[from].done && (stages[to].done || stages[to].now),
      far: large && long,
      a,
      b: Math.min(a, thick(to)),
      p: along(p),
      long: hi - lo,
    };
  });
  // The long lines lie behind, and those that have been walked in front.
  ways.sort((a, b) => a.walked - b.walked || b.long - a.long);
  const id = `rise-${++made}`;
  let g = "";
  const seen = [],
    twigs = new Set();
  for (const w of ways) {
    if (w.far) {
      twigs.add(`${w.from} up`).add(`${w.to} down`);
      g += `<path data-e="${w.from}-${w.to}" class="far${w.walked ? " has" : ""}" d="${ribbon(w.p, w.a, w.b)}"/>`;
      continue;
    }
    // Where one line crosses another, the page shows between them.
    for (const v of seen)
      if (v.from !== w.from && v.to !== w.to)
        for (const i of crossings(w.p, v.p)) {
          const near = w.p.slice(Math.max(0, i - 3), i + 5);
          g += `<path class="gap" d="M${near.map(([x, y]) => `${f(x)} ${f(y)}`).join("L")}" stroke-width="${f((w.a + w.b) / 2 + 5)}"/>`;
        }
    seen.push(w);
    g += `<path data-e="${w.from}-${w.to}" class="${w.walked ? "has" : ""}" d="${ribbon(w.p, w.a, w.b)}"/>`;
  }
  // Three dots say that something farther away is joined here.
  for (const t of twigs) {
    const [i, up] = [parseInt(t), t.endsWith("up")],
      s = up ? -1 : 1;
    for (const n of [0, 1, 2])
      g += `<circle cx="${f(at[i][0] + wide[i] / 2 - 24)}" cy="${f(at[i][1] + s * (tall[i] / 2 + 6 + n * 5.5))}" r="${2 - n * 0.3}"/>`;
  }
  const svg = `<defs><linearGradient id="${id}" gradientUnits="userSpaceOnUse" x1="0" y1="${f(H)}" x2="0" y2="0"><stop offset="0" class="rise-foot"/><stop offset="1" class="rise-top"/></linearGradient></defs><g class="ways" style="--rise:url(#${id})">${g}</g>`;
  return {
    width: W,
    height: Math.round(H),
    svg,
    at,
    wide,
    tall,
  };
}
