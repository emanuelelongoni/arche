// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "tag mid") => (S("text", { x, y, class: cls }, to).textContent = text);
const seg = (to, p, q, cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, to);
const dot = (to, [cx, cy], r, cls) => S("circle", { cx, cy, r, class: cls }, to);

/** Beats on a line, and an arch for each throw. Arches of one ball have one colour. */
function arches(svg, a, { beats = 14, left = 30, step = 44, base = 250, tall = 200 } = {}) {
  const n = a.length, x = (t) => left + step * t, bad = X.clash(a), good = X.works(a), colour = new Map();
  let fresh = 0;
  const high = Math.min(1, tall / ((Math.max(...a, 1) * step) / 2));
  for (let t = -Math.max(...a); t < beats; t++) {
    const h = a[X.mod(t, n)];
    if (h === 0) continue;
    if (!colour.has(t)) colour.set(t, fresh++);
    if (good) colour.set(t + h, colour.get(t));
    if (t + h <= 0) continue;
    const r = (h * step) / 2;
    S("path", { d: `M${x(t)} ${base}A${r} ${r * high} 0 0 1 ${x(t + h)} ${base}`, class: `arch ${good ? `arch--${colour.get(t) % 6}` : bad[X.mod(t, n)] ? "arch--bad" : "arch--dull"}` }, svg);
  }
  for (let t = 0; t < beats; t++) {
    dot(svg, [x(t), base], 5, "ink");
    word(svg, [x(t), base + 34], String(a[t % n]), `tag mid ${t < n ? "" : "pale"}`);
  }
}
const row = (a) => a.map((x) => `$${x}$`).join(", ");

export const pieces = {
  throws(box) {
    const svg = picture(box, "0 0 630 300", "Throws on a line of beats"), says = line();
    let a = [5, 4, 3];
    const spot = document.createElement("div");
    spot.className = "four";
    const draw = () => {
      svg.replaceChildren();
      arches(svg, a);
      say(says, X.works(a) ? `The row ${row(a)} can be juggled. Different balls have different colours.` : `In the row ${row(a)} two balls come down on the same beat. Their throws are red.`);
    };
    const keys = () => spot.replaceChildren(...a.map((_, i) => slider(`Beat ${i + 1}`, 0, 9, 1, a[i], (v) => ((a[i] = Number(v)), draw()))));
    box.append(says, spot, choice([[2, "Period 2"], [3, "Period 3"], [4, "Period 4"]], 3, (v) => ((a = [5, 4, 3, 2].slice(0, Number(v))), keys(), draw())));
    keys();
    draw();
  },

  swap(box) {
    const svg = used(box, "0 0 640 330", "A trick, and its landings"), says = line(), tricks = [[7, 5, 3, 1, 4], [8, 4, 0, 4], [6, 1, 5], [5, 7, 1, 3]];
    let which = 0, a = tricks[0], n = 0;
    const draw = (focus) => {
      svg.replaceChildren();
      arches(svg, a.map((x) => Math.max(0, x)), { beats: 13, left: 56, base: 225, tall: 190 });
      a.forEach((x, i) => {
        const g = group(svg, { class: "key", "data-at": i });
        S("rect", { x: 56 + 44 * i - 19, y: 272, width: 38, height: 42, rx: 7 }, g);
        word(g, [56 + 44 * i, 300], "⇄");
        press(g, `Beat ${i + 1}, number ${x}. Exchange the landing with the next beat`, () => {
          const b = X.swap(a, i);
          if (b.some((y) => y < 0)) return say(says, `That would need a throw back in time. The row stays ${row(a)}.`);
          a = b;
          n++;
          draw(i);
        });
      });
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`).focus();
      const flat = a.every((x) => x === a[0]);
      say(says, `The row is ${row(a)}, with $${X.balls(a)}$ balls. Sum of the squares: $${a.reduce((s, x) => s + x * x, 0)}$. ${flat ? "All numbers are equal." : n === 0 ? "Press one of the keys under the first beats." : `$${n}$ ${n === 1 ? "exchange" : "exchanges"} so far.`}`);
    };
    box.append(says, buttons([["Begin again", () => ((a = tricks[which]), (n = 0), draw())], ["Another trick", () => ((which = (which + 1) % tricks.length), (a = tricks[which]), (n = 0), draw())]]));
    draw();
  },

  cards(box) {
    const svg = used(box, "0 0 640 400", "Four cards, and the trick that they give"), says = line();
    let cards = [3, 1, 2, 3];
    const y = (place) => 300 - 50 * place;
    const draw = (focus) => {
      svg.replaceChildren();
      const top = Math.max(...cards);
      for (let t = 0; t < 8; t++) {
        const c = cards[t % 4], x = 32 + 72 * t, g = group(svg, { class: `card ${t < 4 ? "" : "card--copy"}`, "data-at": t });
        S("rect", { x, y: 20, width: 72, height: 320, class: "sheet" }, g);
        for (let p = 1; p <= 4; p++) {
          const cls = p <= top ? "thread" : "thread thread--none";
          if (c >= p && p > 1) S("path", { d: `M${x} ${y(p)}C${x + 40} ${y(p)} ${x + 32} ${y(p - 1)} ${x + 72} ${y(p - 1)}`, class: cls }, g);
          else if (p > c) seg(g, [x, y(p)], [x + 72, y(p)], cls);
        }
        if (c > 0) S("path", { d: `M${x} ${y(1)}C${x + 20} ${y(1)} ${x + 26} ${y(0) - 4} ${x + 34} ${y(0) - 4}C${x + 52} ${y(0) - 4} ${x + 44} ${y(c)} ${x + 72} ${y(c)}`, class: "thread thread--hand" }, g), dot(g, [x + 34, y(0) - 4], 7, "ink");
        word(g, [x + 36, 328], String(c));
        if (t < 4) press(g, `Card ${c} on beat ${t + 1}. Press to change`, () => ((cards[t] = (c + 1) % 5), draw(t)));
      }
      X.trick(cards).forEach((h, i) => word(svg, [68 + 72 * i, 380], String(h), "tag mid big"));
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`).focus();
      say(says, `Cards: ${row(cards)}. Trick: ${row(X.trick(cards))}, with $${top}$ ${top === 1 ? "ball" : "balls"}. Press a card to change it.`);
    };
    box.append(says);
    draw();
  },

  deck(box) {
    const svg = picture(box, "0 0 640 230", "Eight cards from the top to the bottom"), says = line(), random = X.dice(5);
    let p = X.packet(8), n = 0, done = false;
    const draw = () => {
      svg.replaceChildren();
      p.forEach((c, i) => {
        const x = 14 + 77 * i;
        S("rect", { x, y: 20, width: 70, height: 104, rx: 8, class: c.up ? (c.name % 2 ? "face face--red" : "face face--blue") : "back" }, svg);
        if (c.up) word(svg, [x + 35, 82], String(c.name), "tag mid big light");
        else for (const k of [0, 1, 2]) seg(svg, [x + 14, 45 + 26 * k], [x + 56, 45 + 26 * k], "weave");
        word(svg, [x + 35, 156], String(i + 1), "tag mid pale");
      });
      word(svg, [22, 195], "top", "tag pale");
      word(svg, [618, 195], "bottom", "tag pale end");
      const up = p.filter((c) => c.up), red = up.filter((c) => c.name % 2).length;
      say(says, done ? `Every second card has been turned over. Face up: $${red}$ red and $${up.length - red}$ blue.` : n === 0 ? "All cards lie face down. Red and blue follow each other by turns." : `$${n}$ ${n === 1 ? "operation" : "operations"}. Face up: $${red}$ red and $${up.length - red}$ blue.`);
    };
    const act = (f) => () => {
      if (done) (p = X.second(p)), (done = false);
      p = f(p);
      n++;
      draw();
    };
    box.append(says, buttons([
      ["Cut", act((q) => X.cut(q, 1 + Math.floor(7 * random())))],
      ["Turn over the two top cards", act((q) => X.turn(q, 2))],
      ["Mix for a long time", () => { if (done) (p = X.second(p)), (done = false); for (let i = 0; i < 40; i++) p = random() < 0.5 ? X.cut(p, 1 + Math.floor(7 * random())) : X.turn(p, 2); n += 40; draw(); }],
      ["Turn over every second card", () => ((p = X.second(p)), (done = !done), draw())],
      ["New packet", () => ((p = X.packet(8)), (n = 0), (done = false), draw())],
    ]));
    draw();
  },

  tracks(box) {
    const svg = picture(box, "0 0 640 300", "An endless track, and its copy"), says = line();
    let kind = "walk", shift = 0.25, over = false;
    const unit = 160;
    const foot = (g, x, y, left, cls) => {
      const k = left ? -1 : 1;
      const f = S("g", { transform: `translate(${x} ${y}) scale(1 ${k})`, class: cls }, g);
      S("path", { d: "M-34 2C-34 -12 -20 -13 -8 -9C6 -5 14 -16 27 -12C40 -7 38 12 24 14C6 17 -34 18 -34 2Z" }, f);
      for (let i = 0; i < 4; i++) S("circle", { cx: 42 - 3 * i, cy: -9 + 7 * i, r: 4.2 - 0.5 * i }, f);
    };
    const draw = () => {
      svg.replaceChildren();
      seg(svg, [0, 150], [640, 150], "axis");
      const feet = [];
      for (let t = -3; t <= 7; t++) feet.push([t, true], [kind === "walk" ? t + 0.5 : t, false]);
      for (const [t, left] of feet) foot(svg, unit * t, left ? 105 : 195, left, "sole");
      for (const [t, left] of feet) foot(svg, unit * (t + shift), left !== over ? 105 : 195, left !== over, "sole sole--copy");
      const fits = kind === "walk" ? Number.isInteger(shift) === !over && Number.isInteger(2 * shift) : Number.isInteger(shift);
      say(says, `Shifted by $${shift}$${over ? " and mirrored in the middle line" : ""}. ${fits ? `The copy fits. ${over ? "Left and right are exchanged." : "Left feet lie on left feet."} Done twice, this is a shift by $${2 * shift}$.` : "The copy does not fit."}`);
    };
    box.append(says, slider("Shift", -1, 2, 0.25, shift, (v) => ((shift = Number(v)), draw())), choice([["no", "Not mirrored"], ["yes", "Mirrored"]], "no", (v) => ((over = v === "yes"), draw())), choice([["walk", "Walking"], ["hop", "Hopping"]], kind, (v) => ((kind = v), draw())));
    draw();
  },

  random(box) {
    const svg = picture(box, "0 0 560 520", "Numbers in a ring, each with an arrow to the next one"), says = line();
    let m = 18, a = 5, c = 3;
    const spot = document.createElement("div");
    const draw = () => {
      svg.replaceChildren();
      const { next, rings } = X.rings(a, c, m), at = (x, r = 205) => [280 + r * Math.sin((2 * Math.PI * x) / m), 260 - r * Math.cos((2 * Math.PI * x) / m)];
      const single = X.gcd(a, m) === 1;
      const of = new Map(rings.flatMap((r, i) => r.map((x) => [x, single ? i % 6 : 5])));
      for (let x = 0; x < m; x++) {
        const y = next[x], [p, q] = [at(x), at(y)];
        if (x === y) { const o = at(x, 228); dot(svg, o, 13, `loop arch--${of.get(x)}`); continue; }
        const d = Math.hypot(q[0] - p[0], q[1] - p[1]), u = [(q[0] - p[0]) / d, (q[1] - p[1]) / d], e = [q[0] - 17 * u[0], q[1] - 17 * u[1]];
        seg(svg, p, e, `way arch--${of.get(x)}`);
        S("polygon", { points: `${e} ${e[0] - 12 * u[0] - 6 * u[1]},${e[1] - 12 * u[1] + 6 * u[0]} ${e[0] - 12 * u[0] + 6 * u[1]},${e[1] - 12 * u[1] - 6 * u[0]}`, class: `tip tip--${of.get(x)}` }, svg);
      }
      for (let x = 0; x < m; x++) dot(svg, at(x), 15, "place"), word(svg, [at(x)[0], at(x)[1] + 5], String(x), "tag mid small");
      const z = next.findIndex((y, x) => x === y);
      say(says, !single ? `$a = ${a}$ and $${m}$ have a common divisor. So two arrows lead to the same number, and some numbers are never reached.` : `${rings.length === 1 ? "A single ring through all numbers." : `$${rings.length}$ rings.`} ${z < 0 ? "No number leads to itself." : `The number $${z}$ leads to itself.`}`);
    };
    const keys = () => spot.replaceChildren(slider("a", 1, m - 1, 1, a, (v) => ((a = Number(v)), draw())), slider("c", 0, m - 1, 1, c, (v) => ((c = Number(v)), draw())));
    box.append(says, spot, choice([[10, "Modulo 10"], [16, "Modulo 16"], [18, "Modulo 18"]], m, (v) => ((m = Number(v)), (a = Math.min(a, m - 1)), (c = Math.min(c, m - 1)), keys(), draw())));
    keys();
    draw();
  },

  lamps(box) {
    const svg = picture(box, "0 0 640 210", "A street with lamps, and the lamplighter"), says = line(), edge = 5;
    let lit = new Set(), at = 0, last;
    const draw = (note = "") => {
      svg.replaceChildren();
      const x = (k) => 320 + 56 * k, far = (l, n) => X.home([...l], n), now = far(lit, at);
      seg(svg, [0, 130], [640, 130], "street");
      for (let k = -edge; k <= edge; k++) {
        seg(svg, [x(k), 130], [x(k), 70], "post");
        dot(svg, [x(k), 56], 17, `lamp ${lit.has(k) ? "is-on" : ""}`);
        word(svg, [x(k), 196], k === 0 ? "home" : String(k).replace("-", "−"), "tag mid small");
      }
      dot(svg, [x(at), 102], 9, "man");
      S("path", { d: `M${x(at) - 12} 130L${x(at)} 108L${x(at) + 12} 130Z`, class: "man" }, svg);
      const other = new Set(lit);
      if (!other.delete(at)) other.add(at);
      const end = far(lit, at - 1) < now && far(lit, at + 1) < now && far(other, at) < now;
      const way = last === undefined || last === now ? "" : now > last ? "Further away than before." : "Nearer than before.";
      say(says, note || `$${now}$ ${now === 1 ? "move" : "moves"} to get home. ${way} ${end ? "A dead end: each of the three moves brings you nearer." : ""}`);
      last = now;
    };
    const step = (d) => () => (Math.abs(at + d) > edge ? draw("The street goes on, but the picture ends here.") : ((at += d), draw()));
    box.append(says, buttons([["One lamp to the left", step(-1)], ["Switch", () => (lit.delete(at) || lit.add(at), draw())], ["One lamp to the right", step(1)], ["Begin again", () => ((lit = new Set()), (at = 0), (last = undefined), draw())]]));
    draw();
  },
};
