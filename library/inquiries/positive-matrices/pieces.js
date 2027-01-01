// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as X from "./math.js";

const say = (node, words) => (node.innerHTML = inline(words));
const text = (parent, x, y, t, cls = "pm-t") => Object.assign(S("text", { x, y, class: cls }, parent), { textContent: t });
/** A square with a sign in it. `set(sign, class)` changes it. */
function square(svg, x, y, size) {
  const g = S("g", {}, svg), b = S("rect", { x, y, width: size, height: size, rx: 5, class: "pm-box" }, g), t = text(g, x + size / 2, y + size / 2 + Math.min(19, size * 0.7) * 0.36, "");
  t.style.fontSize = `${Math.min(19, size * 0.7)}px`;
  g.set = (sign, cls = "") => ((t.textContent = sign), b.setAttribute("class", `pm-box ${cls}`), t.setAttribute("class", `pm-t ${cls ? "pm-t--on" : ""}`));
  return g;
}
/** A row of small signs that cannot be pressed. */
const signs = (svg, n, per, size, y) => Array.from({ length: n }, (_, i) => square(svg, -((per * size) / 2) + size * (i % per) + 1, y + (size + 4) * Math.floor(i / per), size - 2));
const curve = (parent, pts, cls) => S("path", { d: "M" + pts.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L"), class: cls }, parent);

export const pieces = {
  row(box) {
    const svg = picture(box, "-260 -62 520 124", "Twenty signs in two lines of ten"), says = line(), row = Array(20).fill(0);
    const s = row.map((_, i) => {
      const g = square(svg, -255 + 51 * (i % 10), i < 10 ? -56 : 6, 48);
      press(g, `Sign ${i + 1}`, () => { const no = !row[i] && (row[i - 1] || row[i + 1]); if (!no) row[i] ^= 1; show(no); });
      return g;
    });
    const show = (no) => { s.forEach((g, i) => { g.set(row[i], row[i] ? "on" : ""); g.setAttribute("aria-label", `Sign ${i + 1}: ${row[i]}`); }); say(says, X.sayRow(row, no)); };
    box.append(says, buttons([["All zeros", () => (row.fill(0), show())]]));
    show();
  },

  rule(box) {
    const svg = picture(box, "-250 -170 500 340", "The four places, named by the last two signs, and the arrows between them"), says = line(), at = [[-110, -90], [110, -90], [-110, 90], [110, 90]], off = [];
    const defs = S("defs", {}, svg), m = S("marker", { id: "pm-tip", viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 6, markerHeight: 6, orient: "auto-start-reverse" }, defs);
    S("path", { d: "M0 0L10 5L0 10z", class: "pm-tip" }, m);
    // places 00, 01, 10, 11 at the corners; block xyz is the arrow from xy to yz
    const D = { 0: "M-138 -106C-200 -150 -200 -30 -138 -74", 1: "M-78 -90H78", 2: "M80 -76L-79 62", 3: "M110 -58V58", 4: "M-110 58V-58", 5: "M-80 76L89 -62", 6: "M78 90H-78", 7: "M138 74C200 30 200 150 138 106" };
    const L = { 0: [-206, -86], 1: [0, -102], 2: [-24, -8], 3: [138, 4], 4: [-138, 4], 5: [30, 26], 6: [0, 114], 7: [206, 94] };
    const a = X.BLOCKS.map((b) => { const g = S("g", {}, svg); S("path", { d: D[b], class: "pm-arrow", "marker-end": "url(#pm-tip)" }, g); text(g, L[b][0], L[b][1], X.name(b), "pm-small"); return g; });
    at.forEach(([x, y], i) => { S("circle", { cx: x, cy: y, r: 30, class: "pm-place" }, svg); text(svg, x, y + 7, X.name(i, 2)); });
    const row = buttons(X.BLOCKS.map((b) => [X.name(b), () => { const k = off.indexOf(b); k < 0 ? off.push(b) : off.splice(k, 1); off.sort((x, y) => x - y); show(); }]));
    const show = () => { a.forEach((g, b) => g.setAttribute("class", off.includes(b) ? "pm-off" : "")); [...row.children].forEach((b, i) => b.setAttribute("aria-pressed", off.includes(i))); say(says, X.sayRule(off)); };
    const head = document.createElement("p");
    head.className = "pm-head"; head.textContent = "Forbid blocks:";
    box.append(says, head, row);
    show();
  },

  disc(box) {
    const svg = picture(box, "-270 -112 540 224", "Twelve bits, the signs on the disc, and the bits that are read"), says = line();
    const bits = [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0]; let scratched = [];
    ["bits", "signs", "read"].forEach((t, i) => text(svg, -266, [-92, -16, 60][i], t, "pm-name"));
    const x3 = (i) => -262 + 25 * i, x2 = (i) => -262 + 75 * Math.floor(i / 2) + 37 * (i % 2);
    const up = bits.map((_, i) => { const g = square(svg, x2(i), -84, 34); press(g, `Bit ${i + 1}`, () => ((bits[i] ^= 1), (scratched = []), show())); return g; });
    const mid = Array.from({ length: 21 }, (_, i) => { const g = square(svg, x3(i), -6, 23); press(g, `Sign ${i + 1}`, () => ((scratched = scratched.includes(i) ? scratched.filter((k) => k !== i) : [...scratched, i]), show())); return g; });
    const low = bits.map((_, i) => square(svg, x2(i), 68, 34));
    const show = () => {
      const z = X.encode(bits).map((s, i) => (scratched.includes(i) ? 1 - s : s)), back = X.decode(z);
      up.forEach((g, i) => (g.set(bits[i], bits[i] ? "on" : ""), g.setAttribute("aria-label", `Bit ${i + 1}: ${bits[i]}`)));
      mid.forEach((g, i) => (g.set(z[i], scratched.includes(i) ? "bad" : z[i] ? "on" : ""), g.setAttribute("aria-label", `Sign ${i + 1}: ${z[i]}${scratched.includes(i) ? ", scratched" : ""}`)));
      low.forEach((g, i) => g.set(back[i] ?? "?", back[i] !== bits[i] ? "bad" : back[i] ? "on" : ""));
      say(says, X.sayDisc(bits, z, scratched));
    };
    box.append(says, buttons([["Mend the scratches", () => ((scratched = []), show())]]));
    show();
  },

  coin(box) {
    const svg = picture(box, "-270 -150 540 300", "The mean surprise for each coin that was tried, below a ceiling, and a row of this writer"), says = line();
    const at = (p, h) => [-240 + 480 * p, 70 - 260 * h], top = at(0, X.log2(X.PHI))[1];
    S("line", { x1: -240, y1: 70, x2: 240, y2: 70, class: "pm-axis" }, svg);
    S("line", { x1: -240, y1: top, x2: 240, y2: top, class: "pm-top" }, svg);
    text(svg, 180, top - 8, "ceiling", "pm-name pm-mid");
    const tried = S("g", {}, svg);
    [0, 0.5, 1].forEach((p) => text(svg, at(p, 0)[0], 88, String(p), "pm-small"));
    const d = S("circle", { r: 8, class: "pm-dot" }, svg), row = signs(svg, 24, 24, 21, 104);
    const show = (p) => { const [x, y] = at(p, X.surprise(p)); S("circle", { cx: x, cy: y, r: 3, class: "pm-was" }, tried); d.setAttribute("cx", x); d.setAttribute("cy", y); X.coinRow(p, 24).forEach((s, i) => row[i].set(s, s ? "on" : "")); say(says, X.sayCoin(p)); };
    box.append(says, slider("Chance of a one after a zero", 0, 1, 0.01, 0.5, show));
    show(0.5);
  },

  middle(box) {
    const svg = picture(box, "-270 -130 540 260", "The chance of a one at each of the twenty places"), says = line(), n = 20;
    let rule = "apart", i = 1;
    S("line", { x1: -250, y1: 90, x2: 250, y2: 90, class: "pm-axis" }, svg);
    const bars = Array.from({ length: n }, (_, k) => { const r = S("rect", { x: -248 + 25 * k, width: 21, rx: 2 }, svg); text(svg, -237.5 + 25 * k, 108, String(k + 1), "pm-small"); return r; });
    const show = () => { X.ones(X.RULES[rule], n).forEach((p, k) => { bars[k].setAttribute("y", 90 - 210 * p); bars[k].setAttribute("height", 210 * p); bars[k].setAttribute("class", k === i - 1 ? "pm-bar pm-bar--on" : "pm-bar"); }); say(says, X.sayMiddle(X.RULES[rule], n, i)); };
    box.append(says, choice([["apart", "no $11$"], ["late", "no $001$"], ["both", "no $000$, no $111$"]], rule, (v) => ((rule = v), show())), slider("Place", 1, n, 1, i, (v) => ((i = v), show())));
    show();
  },

  price(box) {
    const svg = picture(box, "-270 -150 540 300", "The share of pairs for each weight, and a row of the best writer"), says = line();
    const at = (t, s) => [-240 + 120 * t, 70 - 220 * s];
    S("line", { x1: -240, y1: 70, x2: 240, y2: 70, class: "pm-axis" }, svg);
    S("line", { x1: -240, y1: 70, x2: -240, y2: -130, class: "pm-axis" }, svg);
    [0.25, 0.5, 0.75].forEach((s) => { S("line", { x1: -240, y1: at(0, s)[1], x2: 240, y2: at(0, s)[1], class: "pm-hair" }, svg); text(svg, -234, at(0, s)[1] - 5, `${100 * s} %`, "pm-name"); });
    [0, 1, 2, 3, 4].forEach((t) => text(svg, at(t, 0)[0], 88, String(t), "pm-small"));
    curve(svg, Array.from({ length: 161 }, (_, i) => at(i / 40, X.priced(i / 40).pairs)), "pm-curve");
    const d = S("circle", { r: 8, class: "pm-dot" }, svg), row = signs(svg, 24, 24, 21, 104);
    const show = (t) => { const [x, y] = at(t, X.priced(t).pairs), z = X.pricedRow(t, 24); d.setAttribute("cx", x); d.setAttribute("cy", y); z.forEach((s, i) => row[i].set(s, s ? (z[i - 1] || z[i + 1] ? "pair" : "on") : "")); say(says, X.sayPrice(t)); };
    box.append(says, slider("Weight of a pair of ones", 0, 4, 0.025, 1, show));
    show(1);
  },

  brackets(box) {
    const svg = picture(box, "-270 -150 540 300", "Opening brackets minus closing brackets, along the row, beginning with 0"), says = line(), n = 72;
    const dice = X.dice(20270101);
    let mirror = false, text0 = X.brackets(n, dice);
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const row = mirror ? X.mirrored(text0) : text0, h = X.heights(row), lo = Math.min(...h), hi = Math.max(...h), k = Math.min(9, 190 / (hi - lo));
      const at = (i, y) => [-252 + 7 * i, 50 - k * (y - lo)];
      S("line", { x1: -252, x2: 252, y1: at(0, 0)[1], y2: at(0, 0)[1], class: "pm-hair" }, g);
      curve(g, h.map((y, i) => at(i, y)), "pm-curve");
      [0, 1].forEach((l) => text(g, 0, 92 + 34 * l, row.slice(36 * l, 36 * (l + 1)).join(""), "pm-row"));
      say(says, X.sayBrackets(row, mirror));
    };
    box.append(says, choice([[false, "From the left"], [true, "From the right"]], mirror, (v) => ((mirror = v), show())), buttons([["Another text", () => ((text0 = X.brackets(n, dice)), show())]]));
    show();
  },

  sheet(box) {
    const svg = picture(box, "-270 -120 540 240", "Bounds for the growth from both sides, for wider and wider sheets"), says = line();
    const x = (v) => -230 + ((v - 1.49) / 0.066) * 460, most = 5; let k = 1;
    S("line", { x1: -240, y1: 90, x2: 240, y2: 90, class: "pm-axis" }, svg);
    [1.49, 1.5, 1.51, 1.52, 1.53, 1.54, 1.55].forEach((v) => { S("line", { x1: x(v), y1: 85, x2: x(v), y2: 95, class: "pm-axis" }, svg); text(svg, x(v), 112, v.toFixed(2), "pm-small"); });
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      for (let j = 1; j <= k; j++) { const [a, b] = X.between(j).map(x), y = -108 + 38 * (j - 1), mid = (a + b) / 2; S("rect", { x: a, y, width: b - a, height: 24, class: j === k ? "pm-bar pm-bar--on" : "pm-bar" }, g); if (b - a < 4) S("path", { d: `M${mid - 5} ${y - 10}h10l-5 9z`, class: "pm-tip" }, g); text(g, b + 14, y + 17, String(2 * j), "pm-name"); }
      say(says, X.saySheet(k) + (X.between(k).map(x).reduce((a, b) => b - a) < 4 ? " A small triangle points to an interval that is too narrow to be seen well." : "") + (k === most ? " This is the last step here." : ""));
    };
    const row = buttons([["Wider by two", () => (k < most && k++, show())], ["Begin again", () => ((k = 1), show())]]);
    box.append(says, row);
    show();
  },
};
