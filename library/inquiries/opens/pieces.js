// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, buttons, choice, slider } from "../draw.js";
import * as X from "./math.js";

const minus = (s) => String(s).replace("-", "−");
const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, x1, y1, x2, y2, cls) => S("line", { x1, y1, x2, y2, class: cls }, parent);
const word = (parent, x, y, text, cls = "small") => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};

export const pieces = {
  looks(box) {
    let which = 2, claim = "is", n = 0;
    const svg = picture(box, "0 0 760 150", "The stretch in which the hidden number must lie"), says = line(), list = el('<ol class="looks__list"></ol>');
    const draw = () => {
      const x = X.hidden[which], k = X.known(x, n), v = X.verdict(claim, k);
      svg.replaceChildren();
      seg(svg, 20, 80, 740, 80, "looks__line");
      if (n) {
        // the picture shows ten times the error of the newest look, around its number
        const c = X.look(x, n), e = 10 ** -n, at = (y) => 380 + ((y - c) / e) * 105;
        S("rect", { x: at(k[0]), y: 58, width: at(k[1]) - at(k[0]), height: 44, rx: 4, class: "looks__known" }, svg);
        const zero = at(Math.round(c)), on = zero > 24 && zero < 736;
        if (on) seg(svg, zero, 44, zero, 116, "looks__mark"), word(svg, zero, 138, minus(Math.round(c)), "looks__num");
        else word(svg, zero < 0 ? 24 : 736, 138, `${zero < 0 ? "← " : ""}${minus(Math.round(c))}${zero < 0 ? "" : " →"}`, `looks__num looks__num--${zero < 0 ? "left" : "right"}`);
        word(svg, 380, 32, "what is still possible", "looks__num");
      }
      list.replaceChildren(...Array.from({ length: n }, (_, i) => el(`<li>${minus(X.look(x, i + 1).toFixed(i + 2))}</li>`)));
      says.innerHTML = inline({ nothing: "You have not looked yet.", yes: "Proved. Every number that is still possible has the property.", no: "Refuted. No number that is still possible has the property.", open: "Perhaps. Some of the numbers that are still possible have the property and others do not." }[v]);
    };
    const set = (f) => (v) => (f(v), draw());
    box.append(
      choice([[0, "First number"], [1, "Second number"], [2, "Third number"]], 2, set((v) => ((which = v), (n = 0)))),
      choice(Object.entries(X.claims).map(([k, c]) => [k, c.text]), "is", set((v) => (claim = v))),
      says,
      buttons([["Look", () => n < 9 && (n++, draw())], ["Begin again", () => ((n = 0), draw())]]),
      list,
    );
    draw();
  },

  ridge(box) {
    let s = 6, t = 0;
    const svg = picture(box, "0 0 760 300", "A ridge between two valleys, and a ball on it"), says = line();
    const X0 = (p) => 380 + p * 300, H = (p) => 70 + 170 * (p * p * (2 - p * p));
    let d = "";
    for (let i = -124; i <= 124; i++) d += `${d ? "L" : "M"}${X0(i / 100)} ${H(i / 100).toFixed(1)}`;
    for (const e of [-1, 1]) S("rect", { x: e < 0 ? 0 : X0(X.VALLEY), y: 0, width: X0(-X.VALLEY), height: 300, class: "ridge__valley" }, svg);
    S("path", { d, class: "ridge__hill" }, svg);
    const ball = S("circle", { r: 17, class: "ridge__ball" }, svg);
    const draw = () => {
      const x = X.startAt(s), p = X.place(x, t);
      ball.setAttribute("cx", X0(p));
      ball.setAttribute("cy", H(p) - 20);
      const start = x ? `$10^{-${11 - Math.abs(s)}}$ to the ${x < 0 ? "left" : "right"} of the top` : "exactly on the top";
      const now = Math.abs(p) >= X.VALLEY ? `it is in the ${p < 0 ? "left" : "right"} valley` : "it is in neither valley";
      says.innerHTML = inline(`The ball was laid ${start}. After $${t.toFixed(1)}$ seconds ${now}.${x ? "" : " It will stay there."}`);
    };
    box.append(says, side(slider("Start", -10, 10, 1, s, (v) => ((s = v), draw())), slider("Time", 0, 30, 0.1, t, (v) => ((t = v), draw()))));
    draw();
  },

  box(box) {
    let b = "A", s = 0;
    const says = line(), cells = el('<ol class="box__cells" start="0"></ol>'), list = el('<ul class="box__claims"></ul>');
    const draw = () => {
      cells.replaceChildren(...X.watched(b, s).map((v, x) => el(`<li class="${v === null ? "" : "box__on"}"><i>${x}</i><b>${v === null ? "…" : v}</b></li>`)));
      list.replaceChildren(...X.states(b, s).map(([text, v]) => el(`<li class="box__${v}"><span>${text}</span><b>${{ open: "perhaps", confirmed: "confirmed", refuted: "refuted" }[v]}</b></li>`)));
      says.textContent = s ? `After ${s} ${s === 1 ? "round" : "rounds"}. In each round one more number is put in, and each number that has been put in gets one more second.` : "Nothing has been put in yet.";
    };
    const go = (k) => () => ((s = Math.min(200, s + k)), draw());
    box.append(
      choice([["A", "Box 1"], ["B", "Box 2"], ["C", "Box 3"], ["D", "Box 4"]], "A", (v) => ((b = v), (s = 0), draw())),
      cells, says,
      buttons([["One round", go(1)], ["Ten rounds", go(10)], ["Begin again", () => ((s = 0), draw())]]),
      list,
    );
    draw();
  },

  twins(box) {
    const N = 60, pts = X.list(1, N), pairs = pts.map((p) => {
      const w = X.address(1, p);
      return { w, p, t: X.at(2, w) };
    });
    let k = 0;
    const svg = picture(box, "0 0 760 400", "Fractions on a line and their partners in a square"), says = line();
    const L = (x) => 170 + x * 225, P = ([x, y]) => [565 + x * 255, 200 - y * 255];
    const rect = (b, cls) => { const [x, y] = P([b[0][0], b[1][1]]), [u, v] = P([b[0][1], b[1][0]]); S("rect", { x, y, width: u - x, height: v - y, class: cls }, svg); };
    const strip = (b, cls) => S("rect", { x: L(b[0][0]), y: 180, width: L(b[0][1]) - L(b[0][0]), height: 40, class: cls }, svg);
    for (let n = 1; n <= 12; n++) {
      strip(X.province(X.whole(1), [0], n), `twins__p twins__p${n % 6}`);
      rect(X.province(X.whole(2), [0, 0], n), `twins__p twins__p${n % 6}`);
    }
    const old = S("g", {}, svg), now = S("g", {}, svg);
    const dot = (g, x, y, r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, g);
    const draw = () => {
      old.replaceChildren();
      now.replaceChildren();
      for (let i = 0; i <= k; i++) {
        const { p, t } = pairs[i], g = i === k ? now : old, c = i === k ? "twins__now" : "twins__old", r = i === k ? 9 : 4;
        dot(g, L(p[0] / p[1]), 200, r, c);
        dot(g, ...P(X.where(t.point)), r, c);
      }
      const { w, p, t } = pairs[k], f = (a, q) => { const d = (function g(a, b) { return b ? g(b, a % b) : Math.abs(a); })(a, q); return minus(q / d === 1 ? a / d : `${a / d}/${q / d}`); };
      says.textContent = `Number ${k + 1} on the line is ${f(...p)}. ${w.length ? `Its address is ${w.join(", ")}.` : "It is the head of the world, and its address is empty."} In the plane this is the address of (${f(t.point[0], t.point[2])}; ${f(t.point[1], t.point[2])}).`;
    };
    const s = slider("Point", 1, N, 1, 1, (v) => ((k = v - 1), draw()));
    box.append(says, s);
    draw();
  },

  ruler(box) {
    let c = 0;
    const svg = picture(box, "0 0 760 230", "The points one, a half, a quarter and so on, under the usual ruler and under the new one"), says = line(), K = 8;
    const draw = () => {
      svg.replaceChildren();
      word(svg, 20, 30, "the usual ruler");
      word(svg, 20, 140, "the new ruler");
      for (const [y, far] of [[70, (x) => 1 - x], [180, (x) => X.ruler(1, x, c)]]) {
        seg(svg, 20, y, 720, y, "ruler__line");
        for (let k = 0; k < K; k++) {
          const u = 720 - 640 * far(2 ** -k);
          if (u < 12) { word(svg, 14, y + 6, "←", "ruler__off"); break; }
          S("circle", { cx: u, cy: y, r: 7, class: "ruler__dot" }, svg);
          if (k < 2) word(svg, u, y + 32, ["1", "½"][k], "ruler__num");
        }
      }
      S("circle", { cx: 80, cy: 70, r: 9, class: "ruler__hole" }, svg);
      word(svg, 80, 102, "0", "ruler__num");
      if (!c) S("circle", { cx: 80, cy: 180, r: 9, class: "ruler__hole" }, svg);
      const a = X.ruler(1 / 64, 1 / 128, 0), b = X.ruler(1 / 64, 1 / 128, c);
      says.textContent = `From 1/64 to 1/128 it is ${a.toFixed(4)} by the usual ruler and ${b.toFixed(c ? 2 : 4)} by the new one. ${c ? "Each step towards the hole is longer than the step before, as soon as one is near enough to it." : "The steps become shorter and shorter."}`;
    };
    box.append(says, slider("Strength", 0, 0.2, 0.002, c, (v) => ((c = v), draw())));
    draw();
  },

  display(box) {
    let way = "right", h = 0;
    const svg = picture(box, "0 0 760 250", "Points that run to three, a usual look at three and a look that rounds down"), says = line(), K = 9;
    const at = (d) => 380 + Math.sign(d) * 340 * Math.abs(d) ** 0.45; // distances near 3 are drawn larger
    const draw = () => {
      svg.replaceChildren();
      const r = 0.8 * 2 ** -h, s = way === "right" ? 1 : -1;
      let inU = 0, inN = 0;
      for (const [y, name, lo] of [[70, "a usual look at 3", -r], [180, "a look that rounds down", 0]]) {
        word(svg, 20, y - 36, name);
        S("rect", { x: at(lo), y: y - 22, width: at(r) - at(lo), height: 44, class: "display__look" }, svg);
        seg(svg, 20, y, 740, y, "display__line");
        seg(svg, 380, y - 28, 380, y + 28, "display__three");
        for (let k = 0; k < K; k++) {
          const d = s * 0.9 * 2 ** -k, on = d >= lo && d < r;
          if (on) lo ? inU++ : inN++;
          S("circle", { cx: at(d), cy: y, r: 7, class: on ? "display__in" : "display__out" }, svg);
        }
        word(svg, 380, y + 50, "3", "display__num");
      }
      says.textContent = `The points come from the ${way}. Of the ${K} points drawn, ${inU} lie in the usual look and ${inN} in the one that rounds down.`;
    };
    box.append(choice([["right", "From the right"], ["left", "From the left"]], way, (v) => ((way = v), draw())), says, slider("Finer", 0, 7, 1, 0, (v) => ((h = v), draw())));
    draw();
  },
};
