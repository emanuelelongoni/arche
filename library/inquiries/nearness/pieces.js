// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group, grip, slider, focused } from "../draw.js";
import * as X from "./math.js";

const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: `nr-word ${cls}` }, svg).textContent = text);
const NAMES = "ABCDE";

export const pieces = {
  draw(box) {
    const FIRST = [[150, 90], [470, 70], [520, 250], [200, 280]];
    let which = "plain", at = FIRST.map((p) => [...p]);
    const HOUR = 48, svg = picture(box, "0 0 640 360", "Four places in the plane, joined by six lines"), lines = group(svg), says = line(), list = el('<div class="nr-cells"></div>');
    const name = (i) => (which === "plain" ? "ABCD" : "HABC")[i];
    const len = (i, j) => Math.hypot(at[i][0] - at[j][0], at[i][1] - at[j][1]) / HOUR;
    const places = at.map((_, i) => grip(svg, {
      label: () => `Place ${name(i)}, ${Math.round(at[i][0])} to the right, ${Math.round(at[i][1])} down`, cls: "", step: 6,
      at: () => at[i], to: ([x, y]) => ((at[i] = [Math.max(24, Math.min(616, x)), Math.max(24, Math.min(336, y))]), draw()),
    }));
    const marks = places.map((g) => S("text", { class: "nr-on", "text-anchor": "middle", dy: "0.35em" }, g));
    const draw = () => {
      lines.replaceChildren();
      let good = 0;
      list.innerHTML = X.tables[which].map(([i, j, want]) => {
        const is = len(i, j), ok = Math.abs(is - want) < 0.12;
        good += ok;
        S("line", { x1: at[i][0], y1: at[i][1], x2: at[j][0], y2: at[j][1], class: ok ? "nr-fits" : "nr-off" }, lines);
        return `<span class="${ok ? "nr-ok" : ""}"><b>${name(i)}${name(j)}</b> ${want} h<i>${ok ? "fits" : `drawn ${is.toFixed(1)}`}</i></span>`;
      }).join("");
      places.forEach((g, i) => (g.draw(), (marks[i].textContent = name(i))));
      says.innerHTML = inline(good === 6 ? "**All six fit.** This is a map." : `${good} of the six distances fit.${which === "valleys" && good === 5 ? " More than five will not." : ""}`);
    };
    box.append(list, says, choice([["plain", "The first table"], ["valleys", "The second table"]], which, (v) => ((which = v), (at = FIRST.map((p) => [...p])), draw())), buttons([["Begin again", () => ((at = FIRST.map((p) => [...p])), draw())]]));
    draw();
  },

  rows(box) {
    let a = 0, b = 2;
    const table = el('<div class="nr-table"></div>'), says = line();
    const pick = (label, get, set) => {
      const c = choice([...NAMES].map((n, i) => [i, n]), get(), (v) => (set(v), draw()));
      const w = el(`<div class="nr-pick"><span>${label}</span></div>`);
      w.append(c);
      return w;
    };
    const draw = () => {
      const g = X.gaps(X.town, a, b), top = Math.max(...g);
      const row = (name, cells, cls) => `<tr class="${cls}"><th>${name}</th>${cells.map((v, i) => `<td class="${a !== b && cls === "nr-gap" && v === top ? "nr-top" : ""}">${v}</td>`).join("")}</tr>`;
      table.innerHTML = `<table><tr><th></th>${[...NAMES].map((n) => `<th>to ${n}</th>`).join("")}</tr>${X.town.map((r, i) => row(`from ${NAMES[i]}`, r, i === a ? "nr-a" : i === b ? "nr-b" : "nr-rest")).join("")}${row("difference", g, "nr-gap")}</table>`;
      says.innerHTML = inline(a === b ? `The same place twice. There is no difference.` : `The rows of ${NAMES[a]} and ${NAMES[b]} differ by at most $${top}$, and the distance from ${NAMES[a]} to ${NAMES[b]} is $${X.town[a][b]}$.`);
    };
    box.append(table, says, pick("One place", () => a, (v) => (a = v)), pick("Another", () => b, (v) => (b = v)));
    draw();
  },

  stemma(box) {
    let o = 0, t = 1;
    const svg = picture(box, "0 0 640 360", "Branches that begin at one copy and part from each other"), layer = group(svg), says = line(), d = X.copies;
    const y = (h) => 330 - 24 * h;
    const draw = () => {
      layer.replaceChildren();
      const order = X.drawing(d, o), col = Object.fromEntries(order.map((x, i) => [x, 110 + 140 * i]));
      const lead = (x, h) => order.filter((z) => z === x || X.together(d, o, x, z) > h + 1e-9);
      const px = (x, h) => {
        const g = lead(x, h);
        return g.reduce((s, z) => s + col[z], 0) / g.length;
      };
      for (const x of order) {
        const cuts = [0, ...new Set(order.filter((z) => z !== x).map((z) => X.together(d, o, x, z))), d[o][x]].filter((h) => h <= d[o][x]).sort((p, q) => p - q);
        for (let i = 0; i + 1 < cuts.length; i++) if (cuts[i + 1] > cuts[i]) {
          const from = px(x, cuts[i] - 1e-6 < 0 ? -1 : cuts[i] - 1e-6), to = px(x, cuts[i]);
          S("path", { d: `M${cuts[i] ? from : 320} ${y(cuts[i])}L${to} ${y(cuts[i])}L${to} ${y(cuts[i + 1])}`, class: "nr-branch" }, layer);
        }
      }
      const now = X.bundles(d, o, t);
      S("line", { x1: 20, x2: 620, y1: y(t), y2: y(t), class: "nr-cut" }, layer);
      S("circle", { cx: 320, cy: y(0), r: 15, class: "nr-place" }, layer);
      word(layer, 320, y(0) + 6, NAMES[o], "nr-on");
      for (const x of order) {
        S("circle", { cx: px(x, d[o][x] - 1e-6), cy: y(d[o][x]), r: 15, class: "nr-place" }, layer);
        word(layer, px(x, d[o][x] - 1e-6), y(d[o][x]) + 6, NAMES[x], "nr-on");
      }
      says.innerHTML = inline(now.length ? `After $${t}$ ${t === 1 ? "change" : "changes"} on the way from ${NAMES[o]}: ${now.map((g) => `**${g.map((x) => NAMES[x]).join(" and ")}**`).join(", ")}${now.some((g) => g.length > 1) ? ". Those named together are still on one branch." : ". All that are left are alone."}` : `Nobody is $${t}$ changes away from ${NAMES[o]}.`);
    };
    box.append(slider("Changes", 0, 12, 1, t, (v) => ((t = v), draw())), says, choice([...NAMES].map((n, i) => [i, `Begin at ${n}`]), o, (v) => ((o = v), draw())));
    draw();
  },

  flat(box) {
    const FIRST = [[180, 70], [430, 50], [540, 260], [120, 250]];
    let p = FIRST.map((q) => [...q]);
    const svg = picture(box, "0 0 640 330", "Four points with their four sides and two diagonals"), lines = group(svg), says = line(), bars = el('<div class="nr-bars"></div>');
    const dots = p.map((_, i) => grip(svg, {
      label: () => `Point ${NAMES[i]}, ${Math.round(p[i][0])} to the right, ${Math.round(p[i][1])} down`, cls: "", step: 10,
      at: () => p[i], to: ([x, y]) => ((p[i] = [Math.round(Math.max(20, Math.min(620, x)) / 10) * 10, Math.round(Math.max(20, Math.min(310, y)) / 10) * 10]), draw()),
    }));
    dots.forEach((g, i) => (S("text", { class: "nr-on", "text-anchor": "middle", dy: "0.35em" }, g).textContent = NAMES[i]));
    const draw = () => {
      lines.replaceChildren();
      const q = p.map(([x, y]) => [x / 50, y / 50]), r = X.diagonals(q), s = r.sides.reduce((a, b) => a + b), c = r.across[0] + r.across[1];
      for (let i = 0; i < 4; i++) S("line", { x1: p[i][0], y1: p[i][1], x2: p[(i + 1) % 4][0], y2: p[(i + 1) % 4][1], class: "nr-side" }, lines);
      for (let i = 0; i < 2; i++) S("line", { x1: p[i][0], y1: p[i][1], x2: p[i + 2][0], y2: p[i + 2][1], class: "nr-across" }, lines);
      dots.forEach((g) => g.draw());
      const w = (v) => Math.min(100, v / 4.4);
      bars.innerHTML = `<span>Sides</span><div>${r.sides.map((v) => `<i style="width:${w(v)}%"></i>`).join("")}</div><span>Diagonals</span><div class="nr-gold">${r.across.map((v) => `<i style="width:${w(v)}%"></i>`).join("")}</div>`;
      says.innerHTML = inline(`The squares of the sides add up to $${s.toFixed(2)}$, those of the diagonals to $${c.toFixed(2)}$. ${r.rest < 1e-9 ? "**Equal.** Here opposite sides are parallel and equally long." : `The sides have $${r.rest.toFixed(2)}$ more.`}`);
    };
    box.append(bars, says, buttons([["Begin again", () => ((p = FIRST.map((q) => [...q])), draw())]]));
    draw();
  },

  crowd(box) {
    let n = 2, seed = 1;
    const K = 40, svg = picture(box, "0 0 640 250", "How often each distance occurs, as a part of the largest possible distance"), layer = group(svg), says = line();
    S("line", { x1: 20, x2: 620, y1: 205, y2: 205, class: "nr-axis" }, svg);
    word(svg, 20, 234, "0", "nr-start");
    word(svg, 320, 234, "half", "");
    word(svg, 620, 234, "all", "nr-end");
    const draw = () => {
      const all = X.crowd(n, K, X.random(seed * 1000 + n)), low = Math.min(...all), high = Math.max(...all), N = 60, bins = Array(N + 1).fill(0);
      for (const c of all) bins[Math.round((c / n) * N)]++;
      const most = Math.max(...bins);
      layer.replaceChildren();
      bins.forEach((b, i) => b && S("rect", { x: 20 + (600 * i) / N - 4.4, width: 8.8, y: 205 - (180 * b) / most, height: (180 * b) / most, class: "nr-bin" }, layer));
      says.innerHTML = inline(`$${K}$ random corners in $${n}$ dimensions, so $${all.length}$ pairs. The two nearest differ in $${low}$ places, the two farthest in $${high}$.${low ? ` That is $${(high / low).toFixed(2)}$ times as many.` : " Some stand in the same corner."}`);
    };
    box.append(says, choice([2, 10, 100, 1000, 10000].map((v) => [v, `$${v === 10000 ? "10\\,000" : v}$`]), n, (v) => ((n = v), draw())), buttons([["Other corners", () => (seed++, draw())]]));
    draw();
  },

  newcomer(box) {
    const f = [2, 2, 2], U = 34, P = [[225, 215], [395, 215]], svg = picture(box, "0 -40 640 420", "Three places with their distances, and a circle around each"), layer = group(svg), says = line();
    P.push([225 + ((36 + 25 - 16) / 10) * U, 215 - Math.sqrt(36 - ((36 + 25 - 16) / 10) ** 2) * U]);
    const draw = () => {
      layer.replaceChildren();
      const bad = X.newcomer(X.three, f), hit = (i) => bad && (bad[0] === i || bad[1] === i);
      P.forEach(([x, y], i) => S("circle", { cx: x, cy: y, r: f[i] * U, class: hit(i) ? "nr-ring nr-bad" : "nr-ring" }, layer));
      for (const [i, j, x, y] of [[0, 1, 0, 26], [0, 2, -16, -4], [1, 2, 18, 0]]) {
        S("line", { x1: P[i][0], y1: P[i][1], x2: P[j][0], y2: P[j][1], class: "nr-road" }, layer);
        word(layer, (P[i][0] + P[j][0]) / 2 + x, (P[i][1] + P[j][1]) / 2 + y, `${X.three[i][j]}`);
      }
      P.forEach(([x, y], i) => (S("circle", { cx: x, cy: y, r: 15, class: "nr-place" }, layer), word(layer, x, y + 6, NAMES[i], "nr-on")));
      const d = bad && X.three[bad[0]][bad[1]];
      says.innerHTML = inline(`$${f.join(", ")}$ hours. ` + (!bad ? "**There can be such a place.** Any two of the circles have a point in common." : bad[2] === "short" ? `No. From ${NAMES[bad[0]]} over the new place to ${NAMES[bad[1]]} it would be $${f[bad[0]] + f[bad[1]]}$ hours, and the table says that one needs $${d}$.` : `No. The new place would be $${f[bad[0]]}$ hours from ${NAMES[bad[0]]}. But one could go there over ${NAMES[bad[1]]} in $${d + f[bad[1]]}$.`));
    };
    box.append(says, ...f.map((v, i) => slider(`From ${NAMES[i]}`, 0, 9, 0.5, v, (w) => ((f[i] = w), draw()))));
    draw();
  },

  house(box) {
    const wish = [1, 2, 1, 1, 2, 2], says = line(), rows = el('<div class="nr-wishes"></div>'), digits = el('<div class="nr-digits"></div>');
    const draw = () => {
      const n = X.resident(wish), b = n.toString(2);
      digits.innerHTML = `<span>${b}</span>`;
      says.innerHTML = inline(`**Number $${n}$ has these distances.** Written with the digits $0$ and $1$ it is $${b}$. From the right, the digits answer the places $0, 1, 2, 3, 4, 5$: a $1$ means the distance $1$, a $0$ means $2$.`);
      [...rows.children].forEach((r, m) => {
        const btn = r.querySelector("button");
        btn.textContent = `Distance ${wish[m]}`;
        btn.setAttribute("aria-label", `Distance to number ${m}: ${wish[m]}. Change it.`);
        btn.classList.toggle("nr-one", wish[m] === 1);
      });
    };
    wish.forEach((_, m) => {
      const r = el(`<div><span>to number ${m}</span><button type="button"></button></div>`);
      r.querySelector("button").onclick = () => ((wish[m] = 3 - wish[m]), draw());
      rows.append(r);
    });
    box.append(rows, digits, says);
    draw();
  },
};
