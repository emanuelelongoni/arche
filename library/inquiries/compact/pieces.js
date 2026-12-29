// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const f1 = (x) => x.toFixed(1);
const join = (list, close = "") => `M${list.map((p) => p.map(f1).join(" ")).join("L")}${close}`;
const seg = (parent, [p, q], cls) => S("line", { x1: f1(p[0]), y1: f1(p[1]), x2: f1(q[0]), y2: f1(q[1]), class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);

export const pieces = {
  balls(box) {
    const svg = picture(box, "0 0 600 330", "A box with numbered balls"), says = line();
    let state, k = 3, all = false, first = 3;
    const draw = () => {
      svg.replaceChildren();
      S("path", { d: "M20 30V300H580V30", class: "balls__box" }, svg);
      [4, 3, 2, 1].forEach((m, c) => {
        const x = 30 + 137 * c, n = state.box[m], shown = Math.min(n, 48);
        for (let i = 0; i < shown; i++) {
          const g = S("g", { transform: `translate(${x + 13 + 21 * (i % 6)} ${284 - 21 * Math.floor(i / 6)})`, class: `balls__ball balls__ball--${m}` }, svg);
          S("circle", { r: 10 }, g);
          S("text", { y: 5 }, g).textContent = m;
        }
        text(svg, [x + 65, 108 - (n > 48 ? 14 : 0)], "balls__count", n > 48 ? X.big(n) : "");
        if (n > 48) text(svg, [x + 65, 112], "balls__dots", "· · ·");
        const b = outs.children[c];
        b.disabled = !n;
      });
      says.textContent = X.ballWords(state);
    };
    const outs = buttons([4, 3, 2, 1].map((m) => [`Take out a ${m}`, () => ((state = X.take(state, m, k, all)), draw())]));
    const begin = (m) => ((first = m), (state = { box: X.boxOf(m), steps: 0 }), draw());
    const put = el(`<div class="balls__put"><span>${inline("Put in for each ball larger than $1$, with the next smaller number:")}</span></div>`);
    put.append(choice([[0, "none"], [1, "1"], [3, "3"], [10, "10"], [1000, "1 000"]], k, (v) => (k = v)));
    box.append(side(says, outs, choice([[false, "One at a time"], [true, "All with this number"]], false, (v) => (all = v)), put, choice([[2, "Begin with a 2"], [3, "with a 3"], [4, "with a 4"]], first, begin)));
    begin(first);
  },

  search(box) {
    const svg = picture(box, "0 0 640 130", "The first twelve places of a stream, as far as the question has looked at them"), says = line();
    let name = "hidden", s;
    const cells = Array.from({ length: 12 }, (_, i) => {
      const g = S("g", { transform: `translate(${10 + 52 * i} 20)`, class: "search__cell" }, svg);
      S("rect", { width: 46, height: 60, rx: 6 }, g);
      S("text", { x: 23, y: 42, class: "search__digit" }, g);
      S("text", { x: 23, y: 86, class: "search__place" }, g).textContent = i + 1;
      return g;
    });
    const asks = el('<p class="search__ask"></p>');
    const draw = () => {
      cells.forEach((g, i) => {
        const hit = s.told.find(([p]) => p === i + 1);
        g.querySelector(".search__digit").textContent = hit ? hit[1] : "";
        g.classList.toggle("told", !!hit);
        g.classList.toggle("last", !!hit && s.told.at(-1) === hit);
      });
      says.textContent = X.searchWords(s);
      for (const b of row.children) b.disabled = s.over && b !== row.lastElementChild;
    };
    const begin = () => ((s = X.newSearch()), draw());
    const row = buttons([["Ask", () => ((s = X.askOnce(s, X.questions[name].ask)), draw())], ["To the end", () => { while (!s.over) s = X.askOnce(s, X.questions[name].ask); draw(); }], ["From the beginning", begin]]);
    const pick = (n) => ((name = n), (asks.innerHTML = inline(X.questions[n].text)), begin());
    box.append(side(choice([["hidden", "Question 1"], ["three", "Question 2"], ["five", "Question 3"], ["mirror", "Question 4"]], name, pick), asks, says, row));
    pick(name);
  },

  umbrellas(box) {
    const svg = picture(box, "-10 0 660 250", "A street, its pieces, and the umbrellas of those who stay"), says = line(), at = (x) => 20 + 600 * x, Y = 205;
    let kind = "left", size = 1, list, cuts;
    const draw = () => {
      svg.replaceChildren();
      for (const { u, v, by } of list) {
        if (by) {
          const a = at(by.x - by.r), b = at(by.x + by.r), h = Math.min(150, 14 + 0.55 * (b - a));
          S("path", { d: `M${f1(a)} ${Y - 10}Q${f1(at(by.x))} ${f1(Y - 10 - 1.7 * h)} ${f1(b)} ${Y - 10}Z`, class: "umbrellas__roof" }, svg);
          seg(svg, [[at(by.x), Y - 10 - 0.85 * h], [at(by.x), Y]], "umbrellas__stick");
        }
      }
      for (const { u, v, by } of list) {
        S("rect", { x: f1(at(u)), y: Y, width: f1(Math.max(0.8, at(v) - at(u) - 1)), height: 16, class: by ? "umbrellas__dry" : "umbrellas__wet" }, svg);
        if (by) S("circle", { cx: f1(at(by.x)), cy: Y + 8, r: 5, class: "umbrellas__who" }, svg);
      }
      [[0, "0"], [1 / 3, "⅓"], [1, "1"]].forEach(([x, n]) => text(svg, [at(x), Y + 42], "umbrellas__name", n));
      const done = list.every((p) => p.by);
      act.children[0].disabled = done || cuts >= 14;
      says.textContent = X.umbrellaWords(list, X.sizes[kind], cuts);
    };
    const begin = () => ((cuts = 0), (list = X.wholeStreet(X.sizes[kind], size)), draw());
    const act = buttons([["Cut the pieces without a keeper", () => (cuts++, (list = X.cutAgain(list, X.sizes[kind], size)), draw())], ["From the beginning", begin]]);
    box.append(side(says, act, choice(Object.entries(X.sizes).map(([n, s]) => [n, s.name]), kind, (n) => ((kind = n), begin())), slider("Size of the umbrellas", 0.2, 1.4, 0.05, size, (v) => ((size = v), begin()))));
    begin();
  },

  hinge(box) {
    const svg = picture(box, "-20 -210 480 420", "Half a form with a hinge at P, and its mirror image"), says = line(), [p, q] = X.sides;
    let deg = 65;
    const ghost = S("path", { class: "hinge__ghost" }, svg), sick = [0, 1].map(() => S("path", { class: "hinge__sickle" }, svg)), tri = S("path", { class: "hinge__triangle" }, svg), base = S("path", { class: "hinge__base" }, svg);
    const tags = ["A", "B", "P"].map((n) => {
      const t = S("text", { class: "hinge__name" }, svg);
      t.textContent = n;
      return t;
    });
    const draw = () => {
      const w = (deg * Math.PI) / 180, c = Math.sqrt(p * p + q * q - 2 * p * q * Math.cos(w)), x = (p * p + c * c - q * q) / (2 * c), h = Math.sqrt(Math.max(0, p * p - x * x)), o = 220 - c / 2;
      const A = [o, 0], B = [o + c, 0], P = [o + x, -h];
      // the sickle over a side: a fixed bow
      const bow = (a, b, flat) => {
        const l = Math.hypot(b[0] - a[0], b[1] - a[1]), n = [(b[1] - a[1]) / l, -(b[0] - a[0]) / l], m = [0, 1].map((i) => (a[i] + b[i]) / 2 + n[i] * l * flat);
        return `M${a.map(f1).join(" ")}Q${m.map(f1).join(" ")} ${b.map(f1).join(" ")}`;
      };
      const one = bow(A, P, 0.2), two = bow(P, B, 0.18);
      sick[0].setAttribute("d", `${one}Z`);
      sick[1].setAttribute("d", `${two}Z`);
      ghost.setAttribute("d", `${flip(A, P, 0.2)} ${flip(P, B, 0.18).replace("M", "L")}Z`);
      tri.setAttribute("d", join([A, P, B], "Z"));
      base.setAttribute("d", join([A, B]));
      [[A, -14, 7], [B, 14, 7], [P, 0, -20]].forEach(([z, dx, dy], i) => (tags[i].setAttribute("x", f1(z[0] + dx)), tags[i].setAttribute("y", f1(z[1] + dy))));
      says.textContent = X.hingeWords(deg);
      function flip(a, b, flat) {
        const l = Math.hypot(b[0] - a[0], b[1] - a[1]), n = [(b[1] - a[1]) / l, -(b[0] - a[0]) / l], m = [0, 1].map((i) => (a[i] + b[i]) / 2 + n[i] * l * flat);
        return `M${f1(a[0])} ${f1(-a[1])}Q${f1(m[0])} ${f1(-m[1])} ${f1(b[0])} ${f1(-b[1])}`;
      }
    };
    box.append(side(slider("Angle of the hinge", 50, 135, 1, deg, (v) => ((deg = v), draw())), says));
    draw();
  },

  squeeze(box) {
    const svg = picture(box, "-250 -170 500 340", "A form K with a disc in it, and the points k, p, d and q"), says = line(), R = 70;
    let turn = 40, eps = 26;
    const form = (v) => [205 * Math.cos(v) + 10, -118 * Math.sin(v)], out = (v) => {
      const n = [Math.cos(v) / 205, -Math.sin(v) / 118], l = Math.hypot(...n);
      return n.map((c) => c / l);
    };
    const ring = (s) => join(Array.from({ length: 120 }, (_, i) => form((i * Math.PI) / 60).map((c) => c * s)), "Z");
    S("path", { d: ring(1), class: "squeeze__form" }, svg);
    S("circle", { r: R, class: "squeeze__disc" }, svg);
    const small = S("path", { class: "squeeze__small" }, svg), wall = S("line", { class: "squeeze__wall" }, svg), way = S("line", { class: "squeeze__way" }, svg), step = S("line", { class: "squeeze__step" }, svg);
    S("circle", { r: 4, class: "squeeze__dot" }, svg);
    text(svg, [-14, 20], "squeeze__name", "0");
    const dots = ["p", "d", "q"].map((n) => [S("circle", { r: 6, class: "squeeze__dot" }, svg), S("text", { class: "squeeze__name" }, svg), n]);
    dots.forEach(([, t, n]) => (t.textContent = n));
    const kName = S("text", { class: "squeeze__name" }, svg);
    kName.textContent = "k";
    const put = (l, [a, b]) => ["x1", "y1", "x2", "y2"].forEach((n, i) => l.setAttribute(n, f1([...a, ...b][i])));
    const hand = grip(svg, { label: () => "The point k", cls: "squeeze__hand", step: 14, at: () => form((turn * Math.PI) / 180), to: ([x, y]) => ((turn = (Math.atan2(-y / 118, (x - 10) / 205) * 180) / Math.PI), draw()) });
    const draw = () => {
      const v = (turn * Math.PI) / 180, k = form(v), n = out(v), s = 1 - eps / R, p = k.map((c) => c * s), d = n.map((c) => c * R), z = p.map((c, i) => c + eps * n[i]), along = [-n[1], n[0]];
      small.setAttribute("d", ring(s));
      put(wall, [p.map((c, i) => c - 95 * along[i]), p.map((c, i) => c + 95 * along[i])]);
      put(way, [k, d]);
      put(step, [p, z]);
      [p, d, z].forEach((w, i) => {
        dots[i][0].setAttribute("cx", f1(w[0]));
        dots[i][0].setAttribute("cy", f1(w[1]));
        const away = [[-20, 0], [0, 0], [0, 0]][i], shift = i === 0 ? [-n[0] * 20 + away[0] * 0, -n[1] * 20] : i === 1 ? [-n[0] * 20, -n[1] * 20] : [along[0] * -20, along[1] * -20];
        dots[i][1].setAttribute("x", f1(w[0] + shift[0]));
        dots[i][1].setAttribute("y", f1(w[1] + shift[1] + 7));
      });
      kName.setAttribute("x", f1(k[0] + 24 * n[0]));
      kName.setAttribute("y", f1(k[1] + 24 * n[1] + 7));
      hand.draw();
      says.innerHTML = inline(`The distance from $p$ to $q$ is $\\varepsilon$, and $\\varepsilon$ is ${Math.round((100 * eps) / R)} % of $r$. The point $q$ divides the segment from $k$ to $d$ in the ratio $\\varepsilon : (r - \\varepsilon)$.`);
    };
    box.append(side(slider("Size of ε", 6, 64, 1, eps, (v) => ((eps = v), draw())), says));
    draw();
  },

  cells(box) {
    const K = 400, svg = picture(box, "-6 -6 412 412", "Two forms on squared paper"), says = line();
    let n = 4, at = [0.62, 0.42], size = 0.8;
    const fixed = X.moved(X.egg, [0.47, 0.53], 1);
    const grid = S("g", {}, svg), one = S("path", { class: "cells__form cells__form--one" }, svg), two = S("path", { class: "cells__form cells__form--two" }, svg);
    const big = (form) => join(form.map((p) => p.map((v) => v * K)), "Z");
    one.setAttribute("d", big(fixed));
    const hand = grip(svg, { label: () => "Second form", cls: "cells__hand", step: 6, at: () => at.map((v) => v * K), to: ([x, y]) => ((at = [Math.max(0.33, Math.min(0.67, x / K)), Math.max(0.27, Math.min(0.73, y / K))]), draw()) });
    const draw = () => {
      const second = X.moved(X.egg, at, size), a = X.table(fixed, n), b = X.table(second, n), h = K / n;
      grid.replaceChildren();
      a.forEach((x, k) => S("rect", { x: f1((k % n) * h), y: f1(Math.floor(k / n) * h), width: f1(h), height: f1(h), class: `cells__cell${x && b[k] ? " cells__cell--both" : x ? " cells__cell--one" : b[k] ? " cells__cell--two" : ""}` }, grid));
      two.setAttribute("d", big(second));
      hand.draw();
      says.textContent = X.cellWords(a, b, n, X.distance(fixed, second));
    };
    box.append(side(says, slider("Size of the second form", 0.6, 1.1, 0.01, size, (v) => ((size = v), draw())), choice([4, 8, 16, 32].map((v) => [v, `${v} by ${v}`]), n, (v) => ((n = v), draw()))));
    draw();
  },

  returns(box) {
    const svg = picture(box, "0 0 640 236", "The beginning of a text, with a part that is marked wherever it comes"), says = line(), W = 32;
    let name = "morse", start = 2, length = 3, letters;
    const nodes = Array.from({ length: 160 }, (_, i) => {
      const g = S("g", { transform: `translate(${(i % W) * 20} ${Math.floor(i / W) * 46 + 4})`, class: "returns__letter" }, svg);
      S("rect", { width: 19, height: 34 }, g);
      S("text", { x: 9.5, y: 25 }, g);
      return g;
    });
    const draw = () => {
      const list = X.places(letters.slice(0, 200), start, length), on = new Set(list.flatMap((p) => Array.from({ length }, (_, i) => p + i)));
      nodes.forEach((g, i) => {
        g.querySelector("text").textContent = letters[i];
        g.classList.toggle("on", on.has(i));
        g.classList.toggle("chosen", i >= start && i < start + length);
      });
      says.textContent = X.returnWords(letters, start, length);
    };
    const pick = (n) => ((name = n), (letters = X.beginning(n, 10000)), draw());
    box.append(side(says, slider("Where the part begins", 0, 60, 1, start, (v) => ((start = v), draw())), slider("Its length", 1, 9, 1, length, (v) => ((length = v), draw())), choice(Object.entries(X.texts).map(([k, t]) => [k, t.name]), name, pick)));
    pick(name);
  },

  ramp(box) {
    const svg = picture(box, "-320 -150 640 300", "A road from the lower left to the upper right"), says = line(), K = 290, H = 105;
    let a = -0.8, b = 0.7, even = false, best;
    const price = S("g", {}, svg), road = S("path", { class: "ramp__road" }, svg);
    const hand = (label, get, put, y) => grip(svg, { label: () => label, cls: "ramp__hand", step: 8, at: () => [get() * K, y], to: ([x]) => (put(x / K), draw()) });
    const low = hand("Foot of the slope", () => a, (x) => (a = Math.max(-1, Math.min(b - 0.02, x))), H), high = hand("Top of the slope", () => b, (x) => (b = Math.min(1, Math.max(a + 0.02, x))), -H);
    const sheet = () => {
      price.replaceChildren();
      for (let i = -29; i < 30; i++) S("rect", { x: i * 10, y: 128, width: 10, height: 12, class: "ramp__price", "fill-opacity": even ? 0.6 : (0.03 + 0.97 * ((i + 0.5) / 30) ** 2).toFixed(3) }, price);
    };
    const draw = () => {
      best = Math.min(best, X.cost(a, b, even));
      road.setAttribute("d", join([[-K, H], [a * K, H], [b * K, -H], [K, -H]]));
      low.draw();
      high.draw();
      says.textContent = X.roadWords(a, b, even, best);
    };
    const begin = (v) => ((even = v), (a = -0.8), (b = 0.7), (best = Infinity), sheet(), draw());
    box.append(side(says, choice([[false, "Cheap in the middle"], [true, "The same price everywhere"]], false, begin)));
    begin(false);
  },
};
