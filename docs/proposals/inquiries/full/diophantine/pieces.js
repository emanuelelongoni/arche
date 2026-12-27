import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
/** A large number in groups of three. */
const wide = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, "\\,").replace("-", "−");
const word = (svg, x, y, cls, text) => (S("text", { x, y, class: cls }, svg).textContent = text);

export const pieces = {
  far(box) {
    const TOP = 30, says = line(), row = el('<div class="reach" aria-hidden="true"></div>');
    const list = [2, 13, 61, 991].map((d) => [d, `$x^2 - ${d}y^2 = 1$`]);
    let d = 13, k = 0;
    const cells = Array.from({ length: TOP }, (_, i) => el(`<span>${i + 1}</span>`));
    row.append(...cells);
    const at = () => (d === 3 ? 0 : m.digits(m.pell(d)[1]));
    const draw = () => {
      const f = at(), found = f && k >= f;
      cells.forEach((c, i) => {
        c.classList.toggle("is-done", i < k && i + 1 !== f);
        c.classList.toggle("is-there", i + 1 === f && k >= f);
      });
      go.children[0].disabled = go.children[1].disabled = found || k >= TOP;
      const y = d === 3 ? "z" : "y";
      if (found) {
        const [x, v] = m.pell(d);
        say(says, `Found: $y = ${wide(v)}$${f < 10 ? ` and $x = ${wide(x)}$` : `. It has $${f}$ digits`}.`);
      } else say(says, k ? `Nothing found. All $${y}$ with up to $${k}$ ${k === 1 ? "digit" : "digits"} have been tried.${k >= TOP ? " That is enough for today." : ""}` : `Nothing has been tried yet.`);
    };
    const step = (n) => () => {
      const f = at();
      k = Math.min(TOP, k + n);
      if (f && k > f) k = f;
      draw();
    };
    const go = buttons([["Ten times as far", step(1)], ["A thousand times as far", step(3)], ["From the start", () => ((k = 0), draw())]]);
    box.append(choice([...list, [3, "$x^2 + y^2 = 3z^2$"]], d, (v) => ((d = v), (k = 0), draw())), go, says, label("Numbers with so many digits have been tried"), row);
    draw();
  },

  clock(box) {
    let name = "five", n = 3;
    const says = line(), wrap = el('<div class="board"></div>'), art = picture(wrap, "0 0 400 400", "All pairs of remainders, x to the right and y upwards");
    const draw = () => {
      art.replaceChildren();
      const yes = m.fits(name, n), w = 360 / n, has = new Set(yes.map(String));
      for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) S("rect", { x: 36 + x * w, y: 4 + (n - 1 - y) * w, width: w * 0.94, height: w * 0.94, class: has.has(`${x},${y}`) ? "board__yes" : "board__no" }, art);
      for (let i = 0; i < n; i++) {
        word(art, 36 + (i + 0.47) * w, 392, "board__name", i);
        word(art, 16, 10 + (n - 1 - i + 0.47) * w, "board__name", i);
      }
      const [x, y] = yes[0] ?? [];
      say(says, yes.length ? `Divisor $${n}$. There is room, for example with the remainders $${x}$ for $x$ and $${y}$ for $y$. This proves nothing.` : `Divisor $${n}$. No field is dark. *The equation has no solution in whole numbers.*`);
    };
    const pick = choice([["five", "$x^2 - 5y^2 = 2$"], ["seven", "$x^3 - 7y^3 = 3$"], ["two", "$x^2 - 2y^2 = 7$"], ["cube", "$y^2 = x^3 + 7$"]], name, (v) => ((name = v), draw()));
    box.append(pick, slider("Divisor", 2, 13, 1, n, (v) => ((n = v), draw())), says, wrap);
    draw();
  },

  ray(box) {
    let a = 4, b = 1;
    const says = line(), left = el("<div></div>"), wrap = el('<div class="ring"></div>'), art = picture(wrap, "-230 -230 460 460", "A circle, a line through its leftmost point, and the second point of the line on the circle");
    const draw = () => {
      art.replaceChildren();
      S("circle", { r: 200, class: "ring__all" }, art);
      S("line", { x1: -225, x2: 225, y1: 0, y2: 0, class: "ring__axis" }, art);
      if (b >= a) {
        S("circle", { cx: -200, cy: 0, r: 7, class: "ring__first" }, art);
        return say(says, `$n$ has to be smaller than $m$, or the first side is not positive.`);
      }
      const [p, q, r] = m.triangle(a, b), x = (200 * p) / r, y = (-200 * q) / r, t = -b / a;
      S("polygon", { points: `0,0 ${x},0 ${x},${y}`, class: "ring__three" }, art);
      const end = Math.min(228, -200 + 226 / -t);
      S("line", { x1: -200, y1: 0, x2: end, y2: t * (end + 200), class: "ring__ray" }, art);
      S("circle", { cx: -200, cy: 0, r: 7, class: "ring__first" }, art);
      S("circle", { cx: x, cy: y, r: 9, class: "ring__second" }, art);
      const g = m.gcd(m.gcd(p, q), r);
      say(says, `Slope $\\frac{${b}}{${a}}$. The sides are $${p}$, $${q}$, $${r}$, for $${p}^2 + ${q}^2 = ${r}^2$. ${g > 1 ? `Divided by $${g}$ they are $${p / g}$, $${q / g}$, $${r / g}$.` : "They have no common factor."}`);
    };
    left.append(slider("$m$", 2, 12, 1, a, (v) => ((a = v), draw())), slider("$n$", 1, 11, 1, b, (v) => ((b = v), draw())), says);
    box.append(left, wrap);
    draw();
  },

  misses(box) {
    let x = 4, y = 3;
    const says = line(), art = picture(box, "0 0 1000 120", "Where the sum lies between two neighbouring squares");
    const draw = () => {
      art.replaceChildren();
      const v = m.miss(x, y), at = 60 + (880 * v.down) / (v.down + v.up);
      S("line", { x1: 60, x2: 940, y1: 40, y2: 40, class: "between__line" }, art);
      for (const [p, r, anchor] of [[60, v.r, "start"], [940, v.r + 1, "end"]]) {
        S("line", { x1: p, x2: p, y1: 18, y2: 62, class: "between__end" }, art);
        S("text", { x: anchor === "start" ? 20 : 980, y: 104, class: "between__name", "text-anchor": anchor }, art).textContent = `${r}²`;
      }
      S("circle", { cx: at, cy: 40, r: 13, class: "between__sum" }, art);
      say(says, `$${x}^4 + ${y}^4 = ${wide(v.s)}$. The nearest square is $${v.at}^2 = ${wide(v.at ** 2)}$, and the sum misses it by $${v.near}$.`);
    };
    box.append(slider("$x$", 2, 20, 1, x, (v) => ((x = v), draw())), slider("$y$", 2, 20, 1, y, (v) => ((y = v), draw())), says);
    box.append(art);
    draw();
  },

  tree(box) {
    const one = [1n, 1n, 1n], says = line(), hand = el('<div class="triple"></div>'), art = picture(box, "0 0 1000 400", "The first solutions as a tree");
    const show = (t) => `$${t.map(wide).join(",\\ ")}$`;
    let t = one, steps = 0;
    const nodes = [];
    const grow = (u, level, y, from) => {
      const k = nodes.push({ t: u, x: [92, 277, 462, 690, 908][level], y, from }) - 1;
      if (level === 4) return;
      const next = [...new Map([0, 1].map((i) => m.swap(u, i)).filter((v) => v[2] > u[2]).map((v) => [String(v), v])).values()];
      next.forEach((v, i) => grow(v, level + 1, next.length === 1 ? y : y + (i ? 1 : -1) * (level === 2 ? 100 : 50), k));
    };
    grow(one, 0, 200);
    const draw = () => {
      hand.replaceChildren(...t.map((v, i) => {
        const b = el(`<button type="button" aria-label="Exchange ${v}">${inline(`$${wide(v)}$`)}</button>`);
        b.addEventListener("click", () => change(i));
        return b;
      }));
      art.replaceChildren();
      for (const { x, y, from } of nodes) if (from !== undefined) S("line", { x1: nodes[from].x, y1: nodes[from].y, x2: x, y2: y, class: "tree__edge" }, art);
      for (const { t: u, x, y } of nodes) {
        const here = String(u) === String(t);
        S("rect", { x: x - 88, y: y - 24, width: 176, height: 48, rx: 6, class: here ? "tree__here" : "tree__node" }, art);
        word(art, x, y + 10, here ? "tree__name tree__name--here" : "tree__name", u.join(", "));
      }
    };
    const change = (i) => {
      const v = m.swap(t, i), up = v[2] > t[2], came = up ? v[2] : v.find((q) => q === 3n * t.filter((_, j) => j !== i).reduce((a, b) => a * b) - t[i]);
      if (v[2] > 10n ** 15n) return say(says, "These numbers are large enough. Now try to go down.");
      say(says, `You have exchanged $${wide(t[i])}$ for $${wide(came)}$, and the largest number ${up ? "grows" : "falls"}. ${String(v) === String(one) ? "*This is the root.* From here all ways lead up." : `Step $${steps + 1}$.`}`);
      t = v;
      steps++;
      draw();
    };
    const start = buttons([one, [5n, 29n, 433n], [29n, 433n, 37666n], [13n, 194n, 7561n]].map((v) => [show(v), () => ((t = v), (steps = 0), say(says, `You stand at ${show(v)}. Which number do you exchange?`), draw())]));
    box.prepend(label("Begin with"), start, label("Press the number that you want to exchange"), hand, says);
    say(says, `You stand at ${show(one)}. Which number do you exchange?`);
    draw();
  },

  street(box) {
    let N = 12;
    const says = line(), art = picture(box, "0 0 1000 220", "The house numbers as columns, those to the left of the friend and those to the right");
    const draw = () => {
      art.replaceChildren();
      const f = m.friend(N), w = 960 / N, h = 200 / N, x = (i) => 20 + i * w;
      const part = (a, b, cls) => a <= b && S("polygon", { points: `${x(a - 1)},210 ${Array.from({ length: b - a + 1 }, (_, i) => `${x(a + i - 1)},${210 - h * (a + i)} ${x(a + i)},${210 - h * (a + i)}`).join(" ")} ${x(b)},210`, class: cls }, art);
      part(1, f.n - 1, "street__left");
      part(f.n + 1, N, "street__right");
      part(f.n, f.n, "street__friend");
      say(says, `$${N}$ houses. ${f.d ? `Best is number $${f.n}$. To the left the sum is $${f.left}$, to the right $${f.right}$.` : `*Number $${f.n}$ is right.* On both sides the sum is $${f.left}$.`}`);
    };
    box.append(slider("Houses", 1, 300, 1, N, (v) => ((N = v), draw())), says, art);
    draw();
  },

  pairs(box) {
    let on = [];
    const says = line(), row = buttons(m.small.map((v, i) => [`$${v[0]} + ${v[1] > 1 ? v[1] : ""}\\sqrt7$`, () => pick(i)]));
    row.classList.add("norms");
    [...row.children].forEach((b, i) => b.append(el(`<small>${inline(`$k = ${m.small[i][2]}$`)}</small>`)));
    const pick = (i) => {
      on = on.includes(i) ? on.filter((j) => j !== i) : [...on.slice(-1), i];
      [...row.children].forEach((b, j) => b.setAttribute("aria-pressed", on.includes(j)));
      say(says, m.talk(on.map((j) => m.small[j])));
    };
    say(says, m.talk([]));
    box.append(says, row);
  },

  cubes(box) {
    const U = 80, R = Math.sqrt(11), says = line(), art = picture(box, "-520 -440 1040 880", "The grid of the numbers a + bs, with the middles of its rectangles");
    const at = (a, b) => [(U * a) / 2, (-U * R * b) / 2];
    S("line", { x1: -520, x2: 520, y1: 0, y2: 0, class: "plane__axis" }, art);
    S("line", { y1: -440, y2: 440, x1: 0, x2: 0, class: "plane__axis" }, art);
    const way = S("line", { class: "plane__way", visibility: "hidden" }, art), goal = S("circle", { r: 24, class: "plane__goal" }, art), image = S("circle", { r: 17, class: "plane__cube", visibility: "hidden" }, art);
    const [gx, gy] = at(8, 2);
    goal.setAttribute("cx", gx);
    goal.setAttribute("cy", gy);
    word(art, gx + 40, gy - 30, "plane__name", "4 + s");
    const dots = [];
    for (let b = -3; b <= 3; b++) for (let a = -12; a <= 12; a++) {
      if ((a - b) % 2) continue;
      const [x, y] = at(a, b), g = S("g", {}, art);
      S("circle", { cx: x, cy: y, r: 36, class: "plane__far" }, g);
      S("circle", { cx: x, cy: y, r: 9, class: b % 2 ? "plane__new" : "plane__old" }, g);
      press(g, m.spell(a, b).replace(/\$|\\frac|[{}]/g, " "), () => {
        dots.forEach((d) => d.classList.toggle("is-on", d === g));
        const [p, q] = m.cube(a, b), [u, v] = at(p, q), inside = Math.abs(u) < 510 && Math.abs(v) < 430;
        for (const n of [way, image]) n.setAttribute("visibility", inside ? "visible" : "hidden");
        for (const [k, w] of Object.entries({ x1: x, y1: y, x2: u, y2: v })) way.setAttribute(k, w);
        image.setAttribute("cx", u);
        image.setAttribute("cy", v);
        say(says, `The cube of ${m.spell(a, b)} is ${m.spell(p, q)}.${p === 8 && q === 2 ? " *That is the one.*" : inside ? "" : " It lies outside the picture."}`);
      });
      dots.push(g);
    }
    say(says, "Press a point. The ring marks $4 + s$.");
    box.prepend(says);
  },

  reports(box) {
    let name = "composite", k = -1;
    const says = line(), grid = el('<div class="hundred" aria-hidden="true"></div>'), cells = Array.from({ length: 100 }, (_, i) => el(`<span>${i + 1}</span>`));
    grid.append(...cells);
    const draw = () => {
      let c = 0;
      cells.forEach((x, i) => {
        const yes = k >= 0 && m.reports[name](i + 1, 10 ** k);
        c += yes;
        x.classList.toggle("is-in", yes);
      });
      go.children[0].disabled = k >= 9;
      say(says, k < 0 ? "Nothing has been tried yet." : `All $y$ up to $${wide(10 ** k)}$ have been tried. $${c}$ numbers have reported, $${100 - c}$ are silent.`);
    };
    const go = buttons([["Ten times as far", () => ((k = Math.min(9, k + 1)), draw())], ["From the start", () => ((k = -1), draw())]]);
    box.append(choice([["composite", "$n = (x+2)(y+2)$"], ["power", "$n = (x+1)(2y+3)$"], ["square", "$x^2 - n(y+1)^2 = 1$"]], name, (v) => ((name = v), (k = -1), draw())), go, says, grid);
    draw();
  },
};
