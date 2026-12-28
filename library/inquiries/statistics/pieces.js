// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const many = (n) => String(Math.round(n)).replace(/\B(?=(\d{3})+$)/g, " ");
const percent = (x, d = 1) => (x > 0 && x < 0.0005 ? "less than 0.1%" : x < 1 && x > 0.9995 ? "nearly 100%" : `${(100 * x).toFixed(d)}%`);
let seed = 20261228;
const fresh = () => X.dice((seed = (seed * 48271) % 2147483647));

export const pieces = {
  box(box) {
    const u = fresh(), size = () => 8 + Math.floor(113 * u());
    let N, t, guess, open, first = true, score = [0, 0, 0, 0], table = null;
    const says = line(), svg = picture(box, "0 0 600 150", "The numbers from 1 to 130, your tickets, and your guess"), g = group(svg), side = el("<div></div>");
    const x = (n) => 16 + (568 * n) / 130;
    const result = el('<p class="box__score"></p>');
    const begin = () => {
      [N, t] = first ? [38, [3, 30, 1, 2]] : ((N = size()), [N, X.draw(N, 4, u)]);
      first = false;
      open = false;
      guess = 65;
      hand.value = guess;
      draw();
    };
    const draw = () => {
      g.replaceChildren();
      if (open) S("rect", { x: x(0.5), y: 40, width: x(N + 0.5) - x(0.5), height: 60, class: "box__true" }, g);
      S("line", { x1: x(0.5), x2: x(130), y1: 100, y2: 100, class: "tick__axis" }, g);
      for (let n = 10; n <= 130; n += 10) (S("line", { x1: x(n), x2: x(n), y1: 100, y2: 106, class: "tick__axis" }, g), n % 20 === 0 && text(g, x(n), 126, n, "tick__name"));
      t.forEach((n) => S("rect", { x: x(n) - 3, y: 54, width: 6, height: 46, class: "box__ticket" }, g));
      S("line", { x1: x(guess), x2: x(guess), y1: 26, y2: 100, class: "box__guess" }, g);
      text(g, Math.max(60, Math.min(540, x(guess))), 18, `your guess: ${guess}`, "tick__name box__word");
      const A = X.rules.average(t), L = X.rules.largest(t);
      says.innerHTML = open ? `The tickets are ${t.join(", ")}. <b>The box held ${N}.</b> You said ${guess}. Twice the average minus 1 says ${A.toFixed(1)}, and the largest with a fourth of it, minus 1, says ${L.toFixed(1)}.` : `The tickets are <b>${t.join(", ")}</b>. How many were in the box?`;
      const typical = (i) => Math.sqrt(score[i] / score[0]).toFixed(1);
      result.textContent = table ? `A thousand boxes. Typical error of "twice the average": ${table.average.toFixed(1)}. Of "the largest and a fourth": ${table.largest.toFixed(1)}.` : score[0] ? `${score[0]} ${score[0] === 1 ? "box" : "boxes"} opened. Typical errors: yours ${typical(1)}, "twice the average" ${typical(2)}, "the largest and a fourth" ${typical(3)}.` : "No box has been opened yet.";
      row.children[0].disabled = open;
    };
    const look = () => {
      if (open) return;
      open = true;
      table = null;
      const e = (v) => (v - N) ** 2;
      score = [score[0] + 1, score[1] + e(guess), score[2] + e(X.rules.average(t)), score[3] + e(X.rules.largest(t))];
      draw();
    };
    const slide = slider("Your guess", 4, 130, 1, 65, (v) => (open || (guess = v), draw())), hand = slide.querySelector("input");
    const row = buttons([["Open the box", look], ["Another box", () => ((table = null), begin())], ["A thousand boxes", () => ((table = X.contest(1000, size, u)), draw())]]);
    side.append(slide, row, result);
    box.append(says, side);
    begin();
  },

  shop(box) {
    let set = [];
    const svg = picture(box, "0 0 600 270", "The totals from 2 to 12, with their price and their worth"), g = group(svg), says = line(), x = (t) => 40 + 50 * (t - 2);
    const cells = X.totals.map((t) => {
      const c = group(svg);
      S("rect", { x: x(t) - 23, y: 8, width: 46, height: 250, class: "shop__cell" }, c);
      const h = (p) => 700 * p;
      S("rect", { x: x(t) - 17, y: 212 - h(X.price[t - 2]), width: 15, height: h(X.price[t - 2]), class: "shop__price" }, c);
      S("rect", { x: x(t) + 2, y: 212 - h(X.worth[t - 2]), width: 15, height: h(X.worth[t - 2]), class: "shop__worth" }, c);
      text(c, x(t), 244, t, "shop__total");
      press(c, `The total ${t}`, () => ((set = set.includes(t) ? set.filter((s) => s !== t) : [...set, t]), draw()));
      return c;
    });
    S("line", { x1: 14, x2: 586, y1: 212, y2: 212, class: "tick__axis" }, g);
    const draw = () => {
      cells.forEach((c, i) => (c.classList.toggle("shop--in", set.includes(i + 2)), c.setAttribute("aria-pressed", set.includes(i + 2))));
      const [p, w] = X.basket(set), n = Math.round(36 * p);
      says.innerHTML = !set.length ? "You have 6 parts of 36 to spend." : n > 6 ? `That costs <b>${n} of 36</b>, more than you have. Give something back.` : `Spent: <b>${n} of 36</b>. An honest friend is accused with the chance ${percent(p)}. Loaded dice are noticed with the chance <b>${percent(w, 0)}</b>.${n === 6 && w > 0.4599 ? " Nobody can do better." : ""}`;
    };
    box.append(el('<p class="shop__key"><span class="shop__k1">price: chance with fair dice</span> <span class="shop__k2">worth: chance with loaded dice</span></p>'), says, buttons([["Give everything back", () => ((set = []), draw())]]));
    draw();
  },

  watch(box) {
    const T = 100000, W = 600, H = 300, x = (n) => 40 + (548 * Math.log10(n / X.FROM)) / Math.log10(T / X.FROM), y = (z) => 262 - 58 * Math.min(4.3, z);
    const svg = picture(box, `0 0 ${W} ${H}`, "How far each person's lead has gone, compared with the root of the number of tosses"), g = group(svg), says = line(), bars = group(svg), u = fresh();
    let list = [], upTo = T;
    S("line", { x1: 40, x2: 588, y1: 262, y2: 262, class: "tick__axis" }, bars);
    S("line", { x1: 40, x2: 588, y1: y(1.96), y2: y(1.96), class: "watch__bar" }, bars);
    const ns = X.range(60).map((i) => Math.round(X.FROM * (T / X.FROM) ** (i / 59)));
    S("path", { d: `M${ns.map((n) => `${x(n).toFixed(1)} ${y(X.learnerBar(n)).toFixed(1)}`).join("L")}`, class: "watch__bar watch__bar--learner" }, bars);
    for (const n of [20, 100, 1000, 10000, 100000]) text(bars, x(n) - (n === T ? 26 : 0), 286, many(n), "tick__name");
    const draw = () => {
      g.replaceChildren();
      list.forEach((w) => {
        const seen = w.trace.filter(([n]) => n <= upTo), over = w.over && w.over <= upTo;
        S("path", { d: `M${seen.map(([n, z]) => `${x(n).toFixed(1)} ${y(z).toFixed(1)}`).join("L")}`, class: `watch__path ${over ? "watch__path--over" : ""}` }, g);
        if (over) S("circle", { cx: x(w.over), cy: y(1.96), r: 4.5, class: "watch__dot" }, g);
      });
      const over = list.filter((w) => w.over && w.over <= upTo).length, rich = list.filter((w) => w.rich && w.rich <= upTo).length;
      says.innerHTML = list.length ? `${list.length === 1 ? "One person has" : `${list.length} people have`} looked after each toss up to ${many(upTo)}. <b>${over}</b> ${over === 1 ? "has" : "have"} been over the usual bar at some time and said "bent!". The upper line was reached by ${rich}.` : "Nobody has begun yet. The line at the bottom is a lead of 0.";
    };
    const add = (k) => {
      if (list.length + k > 200) list = [];
      for (let i = 0; i < k; i++) list.push(X.watcher(T, u));
      draw();
    };
    box.append(says, buttons([["One person", () => add(1)], ["Forty people", () => add(40)], ["Clear", () => ((list = []), draw())]]), choice([[100, "up to $100$ tosses"], [1000, "$1000$"], [10000, "$10\\,000$"], [T, "$100\\,000$"]], upTo, (v) => ((upTo = v), draw())));
    draw();
  },

  column(box) {
    let m = 60, a = 0.05;
    const TOP = 130, svg = picture(box, "0 0 560 520", "Rows are boxes, columns are the largest ticket"), g = group(svg), says = line(), side = el("<div></div>");
    const x = (v) => 52 + (490 * v) / TOP, y = (N) => 470 - (450 * N) / TOP;
    const marks = group(svg);
    const hand = grip(svg, { cls: "grip--you", step: 490 / TOP, at: () => [x(m), 470], label: () => `The largest ticket is ${m}`, to: ([px]) => ((m = Math.max(4, Math.min(TOP, Math.round(((px - 52) * TOP) / 490)))), draw()) });
    const rows = () => {
      g.replaceChildren();
      for (let N = 4; N <= TOP; N++) {
        const from = X.rowFrom(N, a);
        S("rect", { x: x(from - 0.5), y: y(N) - 1.7, width: x(N + 0.5) - x(from - 0.5), height: 3.1, class: "column__row" }, g);
      }
      for (let N = 20; N <= TOP; N += 20) (text(g, 44, y(N) + 6, N, "tick__up"), text(g, x(N), 506, N, "tick__name"));
      text(g, 60, 24, "box N", "tick__left");
      S("line", { x1: 52, x2: 545, y1: 470, y2: 470, class: "tick__axis" }, g);
    };
    const draw = () => {
      const [from, to] = X.column(m, a), top = Math.min(TOP, to);
      marks.replaceChildren();
      S("line", { x1: x(m), x2: x(m), y1: 470, y2: 16, class: "column__line" }, marks);
      S("line", { x1: x(m), x2: x(m), y1: y(from) + 2, y2: y(top) - 2, class: "column__list" }, marks);
      hand.draw();
      says.innerHTML = `The largest ticket is <b>${m}</b>. The list goes from <b>${from}</b> to <b>${to}</b>.${to > TOP ? " Its end lies above the picture." : ""}`;
    };
    side.append(says, choice([[0.2, "$80\\%$"], [0.1, "$90\\%$"], [0.05, "$95\\%$"], [0.01, "$99\\%$"]], a, (v) => ((a = v), rows(), draw())));
    box.append(side);
    rows();
    draw();
  },

  weigh(box) {
    const N = 73, u = X.dice(5), all = [3, 30, 1, 2];
    while (all.length < 24) {
      const t = Math.ceil(u() * N);
      if (!all.includes(t)) all.push(t);
    }
    let k = 4, name = "printer", open = false;
    const TOP = 160, svg = picture(box, "0 0 600 250", "The chances of the sizes of the box"), g = group(svg), says = line(), x = (n) => 14 + (572 * n) / TOP, list = el('<p class="weigh__list"></p>');
    const draw = () => {
      const m = Math.max(...all.slice(0, k)), p = X.posterior(X.priors[name], k, m), top = Math.max(...p), [a, b] = X.middle(p), beyond = p.slice(TOP + 1).reduce((s, v) => s + v, 0);
      g.replaceChildren();
      if (open) S("rect", { x: x(N) - 3, y: 6, width: 6, height: 204, class: "box__true" }, g);
      for (let n = 1; n <= TOP; n++) p[n] > top / 300 && S("rect", { x: x(n) - 1.5, y: 210 - (190 * p[n]) / top, width: 3, height: (190 * p[n]) / top, class: n >= a && n <= b ? "weigh__in" : "weigh__out" }, g);
      S("line", { x1: 14, x2: 586, y1: 210, y2: 210, class: "tick__axis" }, g);
      for (let n = 20; n < TOP; n += 20) text(g, x(n), 236, n, "tick__name");
      list.textContent = `Tickets: ${all.slice(0, k).join(", ")}`;
      says.innerHTML = `With this belief the size lies between <b>${a}</b> and <b>${b}</b> with a chance of at least 95%.${beyond > 0.0005 ? ` Sizes above ${TOP}, outside the picture, have together ${percent(beyond)}.` : ""}${open ? ` There were ${N}.` : ""}`;
      row.children[0].disabled = k >= all.length;
    };
    const row = buttons([["Another ticket", () => ((k = Math.min(all.length, k + 1)), draw())], ["Back to four", () => ((k = 4), draw())], ["Open the box", () => ((open = !open), (row.children[2].textContent = open ? "Close the box" : "Open the box"), draw())]]);
    box.append(says, choice([["printer", "30 to 100, all alike"], ["wide", "4 to 1000, all alike"], ["small", "4 to 1000, small ones much more common"]], name, (v) => ((name = v), draw())), row, list);
    draw();
  },

  urns(box) {
    const u = fresh(), says = line(), svg = picture(box, "0 0 600 236", "What the two machines have printed, and their shares of white"), g = group(svg);
    let machines, urnAt, out, told, right = 0, all = 0;
    const begin = () => {
      urnAt = u() < 0.5 ? 0 : 1;
      machines = [0, 1].map((i) => (i === urnAt ? X.urn(u) : X.coin(u)));
      out = [[], []];
      told = null;
      draw();
    };
    const print = (n) => (told === null && out[0].length < 2000 && machines.forEach((m, i) => X.range(n).forEach(() => out[i].push(m()))), draw());
    const draw = () => {
      g.replaceChildren();
      [0, 1].forEach((i) => {
        const y0 = 118 * i, o = out[i], x = (n) => 300 + (286 * Math.log10(Math.max(1, n))) / Math.log10(2000), y = (v) => y0 + 104 - 90 * v;
        text(g, 14, y0 + 24, i ? "Right hand" : "Left hand", "urns__name");
        o.slice(0, 40).forEach((w, j) => S("circle", { cx: 24 + 25 * (j % 10), cy: y0 + 42 + 20 * Math.floor(j / 10), r: 8, class: w ? "urns__white" : "urns__black" }, g));
        S("rect", { x: 300, y: y(1), width: 286, height: 90, class: "urns__frame" }, g);
        let s = 0;
        const path = o.map((w, j) => ((s += w), [j + 1, s / (j + 1)])).filter(([n]) => n < 60 || n % 10 === 0);
        if (path.length) S("path", { d: `M${path.map(([n, v]) => `${x(n).toFixed(1)} ${y(v).toFixed(1)}`).join("L")}`, class: "urns__path" }, g);
      });
      const share = (o) => percent(o.reduce((a, b) => a + b, 0) / o.length, 0);
      const seen = out[0].length ? `After ${many(out[0].length)} results: ${share(out[0])} white on the left, ${share(out[1])} on the right.` : "Nothing printed yet.";
      says.innerHTML = `${told === null ? seen : `${told === urnAt ? "Right" : "Wrong"}, the urn was on the ${urnAt ? "right" : "left"}.`} ${all ? `So far you were right in <b>${right} of ${all}</b> cases.` : ""}`;
      guess.childNodes.forEach((b) => (b.disabled = told !== null || !out[0].length));
      go.childNodes.forEach((b, i) => i < 2 && (b.disabled = told !== null || out[0].length >= 2000));
    };
    const say = (i) => ((told = i), all++, i === urnAt && right++, draw());
    const go = buttons([["Print 10", () => print(10)], ["Print 200", () => print(200)], ["Two new machines", begin]]), guess = buttons([["The urn is on the left", () => say(0)], ["The urn is on the right", () => say(1)]]);
    box.append(says, go, guess);
    begin();
  },

  stairs(box) {
    const u = fresh(), NS = [10, 100, 1000, 10000, 100000];
    let kind = "tame", k = 0, sample;
    const svg = picture(box, "0 0 420 330", "The staircase of a sample and the true curve"), g = group(svg), side = el("<div></div>"), says = line(), x = (v) => 40 + 330 * v, y = (v) => 296 - 270 * v;
    const begin = () => ((sample = Float64Array.from({ length: NS[k] }, () => X.sources[kind](u)).sort()), draw());
    const draw = () => {
      g.replaceChildren();
      S("path", { d: `M${x(0)} ${y(0)}L${x(1)} ${y(1)}L${x(1.1)} ${y(1)}`, class: "stairs__true" }, g);
      const n = sample.length, pts = [];
      let last = 0;
      sample.forEach((v, i) => {
        if (v > 1) return;
        if (n <= 1000 || i % Math.ceil(n / 600) === 0) (pts.push(`H${x(v).toFixed(1)}`), pts.push(`V${y((i + 1) / n).toFixed(1)}`));
        last = (i + 1) / n;
      });
      S("path", { d: `M${x(0)} ${y(0)}${pts.join("")}H${x(1)}V${y(last)}H${x(1.1)}`, class: "stairs__path" }, g);
      S("line", { x1: 40, x2: 410, y1: 296, y2: 296, class: "tick__axis" }, g);
      for (const v of [0, 0.5, 1]) (text(g, x(v), 322, v, "tick__name"), text(g, 32, y(v) + 6, v, "tick__up"));
      const big = sample.filter((v) => v > 1).length, mean = sample.reduce((a, b) => a + b, 0) / n;
      says.innerHTML = `${many(n)} numbers. The staircase is off by at most <b>${X.gap(sample).toFixed(4)}</b>. The average of the sample is <b>${mean.toFixed(2)}</b>, and the mean of the source is ${kind === "tame" ? "0.50" : "100.50"}.${kind === "trap" ? ` The million came ${big === 0 ? "never" : big === 1 ? "once" : `${big} times`}.` : ""}`;
    };
    side.append(says, choice([["tame", "Always between 0 and 1"], ["trap", "Once in 10 000 a million"]], kind, (v) => ((kind = v), begin())), choice(NS.map((n, i) => [i, `$${n >= 1e4 ? `${n / 1000}\\,000` : n}$`]), k, (v) => ((k = v), begin())), buttons([["Another sample", begin]]));
    box.append(side);
    begin();
  },
};
