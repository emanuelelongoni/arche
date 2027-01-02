import { inline, el, S, picture, line, buttons, choice, slider, press, grip, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
const poly = (pts) => pts.map((p) => p.map((v) => v.toFixed(1)).join(",")).join(" ");

export const pieces = {
  buses(box) {
    let t = 15, s = 85, on = m.BUSES.map(() => true);
    const says = line(), art = picture(box, "0 0 760 300", "The buses between the village and the town");
    const X = (v) => 50 + 5.5 * v;
    const draw = () => {
      const had = focused(box)?.dataset?.key;
      art.replaceChildren();
      for (const [y, name, ty] of [[60, "village", 18], [220, "town", 280]]) {
        S("line", { x1: X(0), x2: X(120), y1: y, y2: y, class: "buses__time" }, art);
        for (let v = 0; v <= 120; v += 30) { S("line", { x1: X(v), x2: X(v), y1: y - 6, y2: y + 6, class: "buses__time" }, art); text({ x: X(v), y: ty, class: "buses__n", "text-anchor": v ? "middle" : "start", ...(v ? {} : { x: 8 }) }, v ? m.clock(v) : `${name} 7:00`, art); }
      }
      const tops = S("g");
      m.BUSES.forEach(([a, b], i) => {
        const at = { x1: X(a), y1: 60, x2: X(b), y2: 220 }, turn = () => ((on[i] = !on[i]), draw());
        S("line", { ...at, class: on[i] ? "buses__bus" : "buses__bus buses__bus--off" }, art);
        S("line", { ...at, class: "buses__press" }, art).addEventListener("click", turn);
        const g = S("g", { "data-key": i }, tops);
        S("circle", { cx: X(a), cy: 60, r: 26, class: "buses__far" }, g);
        S("circle", { cx: X(a), cy: 60, r: 9, class: on[i] ? "buses__door" : "buses__door buses__door--off" }, g);
        press(g, `Bus from ${m.clock(a)} to ${m.clock(b)}, ${on[i] ? "runs" : "cancelled"}`, turn);
      });
      art.append(tops);
      for (const [k, b] of [...tops.children].entries()) if (had === String(k)) b.focus();
      S("path", { d: `M${X(t)} 46 l-13 -20 h26 z`, class: "buses__t" }, art);
      S("path", { d: `M${X(s)} 234 l-13 20 h26 z`, class: "buses__s" }, art);
      say(says, m.busesSay(m.BUSES.filter((_, i) => on[i]), t, s));
    };
    box.prepend(slider("at the stop", 0, 120, 5, t, (v) => ((t = v), draw())), slider("in the town", 0, 120, 5, s, (v) => ((s = v), draw())), says);
    draw();
  },

  path(box) {
    let f = [0, 0, 2, 3, 3, 5, 5, 6];
    const says = line(), art = picture(box, "0 0 560 500", "Columns and the path over them"), W = 58;
    const X = (i) => 48 + W * i, Y = (h) => 480 - W * h;
    const draw = () => {
      const had = focused(box)?.dataset?.key;
      art.replaceChildren();
      for (let n = 0; n < 8; n++) for (let h = 1; h <= 8; h++) {
        const g = S("g", { "data-key": `${n} ${h}` }, art);
        S("rect", { x: X(n), y: Y(h), width: W, height: W, class: f[n] >= h ? "path__full" : "path__free" }, g);
        press(g, `Column ${n + 1}, height ${h}`, () => ((f = m.raise(f, n, h)), draw()));
        if (had === `${n} ${h}`) g.focus();
      }
      let x = 0, h = 0;
      m.steps(f).forEach((k, i) => {
        const up = k === "up", a = [X(x), Y(h)];
        up ? h++ : x++;
        S("line", { x1: a[0], y1: a[1], x2: X(x), y2: Y(h), class: `path__step path__step--${k}` }, art);
        text({ x: up ? a[0] + 17 : a[0] + W / 2, y: up ? a[1] - W / 2 + 7 : a[1] - 9, class: `path__n path__n--${k}` }, i + 1, art);
      });
      say(says, m.pathSays(f));
    };
    box.prepend(says);
    draw();
  },

  discs(box) {
    let P = [[-0.42, 0.3], [0.5, 0.22], [0.02, -0.4]];
    const says = line(), art = picture(box, "0 0 760 440", "Three houses, and where wells can be"), under = S("g", {}, art), K = 190;
    const at = (p) => [380 + K * p[0], 220 + K * p[1]];
    const draw = () => {
      under.replaceChildren();
      for (const p of P) { const [cx, cy] = at(p); S("circle", { cx, cy, r: K, class: "discs__reach" }, under); }
      const two = m.askTwice(P);
      if (two) { S("polygon", { points: poly(two.wells.map(at)), class: "discs__wells" }, under); S("polygon", { points: poly(two.houses.map(at)), class: "discs__houses" }, under); }
      say(says, m.discsSay(P));
      grips.forEach((g) => g.draw());
    };
    const grips = P.map((_, i) => grip(art, { label: () => `House ${i + 1}`, cls: "discs__house", step: 4, at: () => at(P[i]), to: ([x, y]) => {
      P[i] = [Math.max(-1.1, Math.min(1.1, (x - 380) / K)), Math.max(-0.95, Math.min(0.95, (y - 220) / K))];
      draw();
    } }));
    box.prepend(buttons([["Put them one kilometre apart", () => { P = m.EVEN.map((p) => [...p]); draw(); }]]), says);
    draw();
  },

  prices(box) {
    let f = [...m.COSTS], p = 1, many = false;
    const says = line(), art = picture(box, "0 0 760 470", "The costs, and a line with the slope of the price");
    const X = (x) => 90 + 100 * x, Y = (c) => 400 - 28 * c, TOP = 13;
    const draw = () => {
      const had = focused(box)?.dataset?.key;
      art.replaceChildren();
      const clip = S("clipPath", { id: "prices-view" }, S("defs", {}, art));
      S("rect", { x: 50, y: 20, width: 690, height: 420 }, clip);
      S("line", { x1: 50, x2: 740, y1: Y(0), y2: Y(0), class: "prices__axis" }, art);
      const lines = S("g", { "clip-path": "url(#prices-view)" }, art);
      const one = (q, cls) => S("line", { x1: X(-0.5), y1: Y(-0.5 * q - m.earn(f, q)), x2: X(6.6), y2: Y(6.6 * q - m.earn(f, q)), class: cls }, lines);
      if (many) for (const q of m.PRICES) one(q, "prices__faint");
      one(p, "prices__line");
      const on = m.made(f, p);
      f.forEach((c, x) => {
        text({ x: X(x), y: 464, class: "prices__n" }, x, art);
        S("circle", { cx: X(x), cy: Y(c), r: 11, class: `prices__point${on.includes(x) ? " prices__point--on" : ""}` }, art);
        for (const [way, y, h, name] of [[1, 20, Y(c) - 34, "dearer"], [-1, Y(c) + 14, 440 - Y(c) - 14, "cheaper"]]) {
          const g = S("g", { "data-key": `${x} ${way}` }, art);
          S("rect", { x: X(x) - 48, y, width: 96, height: Math.max(h, 10), class: "prices__press" }, g);
          press(g, `${x} tables, cost ${c}: ${name}`, () => ((f[x] = Math.max(0, Math.min(TOP, c + way))), draw()));
          if (had === `${x} ${way}`) g.focus();
        }
      });
      say(says, m.pricesSay(f, p));
    };
    box.prepend(slider("the price $p$", -1, 5, 0.5, p, (v) => ((p = v), draw())), choice([[false, "One price"], [true, "Many prices"]], false, (v) => ((many = v), draw())), says);
    draw();
  },

  keys(box) {
    let n = 2;
    const says = line(), art = picture(box, "0 0 720 250", "The remainders that can be reached");
    const draw = () => {
      const S0 = m.reach(n);
      art.replaceChildren();
      for (let r = 0; r < n; r++) {
        const x = 12 + 70 * (r % 10), y = 10 + 76 * Math.floor(r / 10);
        S("rect", { x, y, width: 62, height: 62, rx: 8, class: `keys__r${S0.has(r) ? " keys__r--on" : ""}${r === 2027 % n ? " keys__r--year" : ""}` }, art);
        text({ x: x + 31, y: y + 41, class: `keys__n${S0.has(r) ? " keys__n--on" : ""}` }, r, art);
      }
      say(says, m.keysSay(n));
    };
    box.prepend(slider("$m$, from $2$ to $30$", 2, 30, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  gates(box) {
    const on = m.GATES.map((_, i) => i < 2), says = line(), t = el('<table class="gates"></table>');
    t.append(el(`<thead><tr><th scope="col">Part</th>${m.REASONS.map(([n]) => `<th scope="col">${n}</th>`).join("")}</tr></thead>`));
    const body = el("<tbody></tbody>");
    const draw = () => {
      [...body.children].forEach((r, i) => { r.className = on[i] ? "gates__in" : ""; r.querySelector("button").setAttribute("aria-pressed", on[i]); });
      say(says, m.gatesSay(m.GATES.filter((_, i) => on[i])));
    };
    m.GATES.forEach((g, i) => {
      const r = el(`<tr><th scope="row"><button type="button">${g.name}</button></th>${m.has(g).map((v) => `<td class="${v ? "gates__yes" : "gates__no"}">${v ? "yes" : "no"}</td>`).join("")}</tr>`);
      r.querySelector("button").addEventListener("click", () => ((on[i] = !on[i]), draw()));
      body.append(r);
    });
    t.append(body);
    box.append(says, t);
    draw();
  },
};
