// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const many = (n) => String(Math.round(n)).replace(/\B(?=(\d{3})+$)/g, " ");
const short = (x, d = 2) => (Math.abs(x) >= 1000 ? many(x) : x.toFixed(d)).replace("-", "−");
const percent = (x) => (x >= 1 ? "100%" : x > 0.9995 ? "nearly 100%" : x < 0.0005 ? "less than 0.1%" : `${(100 * x).toFixed(1)}%`);
let seed = 20261227;
const fresh = () => X.dice((seed = (seed * 48271) % 2147483647));
/** A round number of steps for an axis that reaches up to `top`. */
const steps = (top) => {
  const p = 10 ** Math.floor(Math.log10(top)), u = top / p;
  return p * (u < 1.5 ? 0.5 : u < 3.5 ? 1 : u < 7 ? 2 : 5);
};
const W = 560, H = 300, L = 58, R = 14, T = 14, B = 34;
/** Time runs to the right, each decade as wide as the others. */
const board = (box, label, decades) => {
  const svg = picture(box, `0 0 ${W} ${H}`, label), under = group(svg), over = group(svg);
  const x = (n) => L + ((W - L - R) * Math.log10(Math.max(1, n))) / decades;
  const y = (v, [low, high]) => H - B - ((H - B - T) * (v - low)) / (high - low);
  const axes = ([low, high]) => {
    under.replaceChildren();
    over.replaceChildren();
    const s = steps(Math.max(high, -low));
    for (let v = Math.ceil(low / s) * s; v <= high + 1e-9; v += s) {
      S("line", { x1: L, x2: W - R, y1: y(v, [low, high]), y2: y(v, [low, high]), class: "settle__rule" }, under);
      text(under, L - 8, y(v, [low, high]) + 6, short(v, s < 1 ? 1 : 0), "settle__up");
    }
    for (let k = decades % 2; k <= decades; k += decades > 4 ? 2 : 1) text(under, x(10 ** k) - (k === decades ? 34 : 0), H - 10, many(10 ** k), "settle__right");
  };
  const curve = (points, span, cls) => points.length && S("path", { d: `M${points.map(([n, v]) => `${x(n).toFixed(1)} ${y(Math.min(span[1], Math.max(span[0], v)), span).toFixed(1)}`).join("L")}`, class: `settle__path ${cls}` }, over);
  const dot = (n, v, span, cls) => S("circle", { cx: x(n), cy: y(Math.min(span[1], Math.max(span[0], v)), span), r: 6, class: cls }, over);
  return { svg, axes, curve, dot, over, x, y };
};

export const pieces = {
  machines(box) {
    let kind = "friends", old = [], now;
    const says = line(), b = board(box, "The average, while the number of results grows", 6);
    const begin = () => {
      const u = fresh();
      now = X.history(kind === "friends" ? () => X.wait(u()) : () => X.die(u()));
    };
    const draw = () => {
      const all = [...old, now.trace], top = kind === "die" ? 6.5 : 1.12 * Math.max(4, ...all.flat().map((p) => p[1]));
      b.axes([0, top]);
      if (kind === "die") S("line", { x1: L, x2: W - R, y1: b.y(3.5, [0, top]), y2: b.y(3.5, [0, top]), class: "settle__goal" }, b.over);
      old.forEach((t) => b.curve(t, [0, top], "settle__path--old"));
      b.curve(now.trace, [0, top], "");
      if (now.n) b.dot(now.n, now.average(), [0, top], "settle__dot");
      const who = kind === "die" ? ["roll", "rolls"] : ["friend", "friends"];
      says.textContent = now.n ? `${many(now.n)} ${who[now.n === 1 ? 0 : 1]}. The average is ${short(now.average())}. ${kind === "die" ? `The last roll was ${now.last}.` : `The largest number so far is ${many(now.top)}.`}` : "Nobody has counted yet.";
    };
    const go = (n) => (now.step(Math.min(n, 1e6 - now.n)), draw());
    const again = () => ((old = now.n ? [...old, now.trace].slice(-3) : old), begin(), draw());
    box.append(says, choice([["friends", "Friends at the bus stop"], ["die", "A die"]], kind, (v) => ((kind = v), (old = []), begin(), draw())),
      buttons([["One", () => go(1)], ["100", () => go(100)], ["10 000", () => go(1e4)], ["300 000", () => go(3e5)], ["A fresh history", again]]));
    begin();
    draw();
  },

  width(box) {
    let k = 5, e = 0.05;
    const ns = [10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000];
    const svg = picture(box, "0 0 560 270", "The chances of the shares of heads"), hill = group(svg), side = el("<div></div>"), says = line();
    const x = (s) => 24 + 512 * s;
    const draw = () => {
      const n = ns[k], bars = X.range(n + 1).map((i) => X.heads(n, i, 0.5)), top = Math.max(...bars), w = Math.max(1.4, Math.min(30, (512 / n) * 0.8));
      hill.replaceChildren();
      S("rect", { x: x(0.5 - e), y: 10, width: 1024 * e, height: 220, class: "width__strip" }, hill);
      bars.forEach((p, i) => p > top / 400 && S("rect", { x: x(i / n) - w / 2, y: 230 - (205 * p) / top, width: w, height: (205 * p) / top, class: Math.abs(i / n - 0.5) < e - 1e-12 ? "width__in" : "width__out" }, hill));
      S("line", { x1: 24, x2: 536, y1: 230, y2: 230, class: "settle__axis" }, hill);
      for (const s of [0, 0.25, 0.5, 0.75, 1]) text(hill, x(s), 256, `${100 * s}%`, "settle__right");
      says.textContent = `${many(n)} tosses. Outside the strip: ${percent(X.outside(n, 0.5, e))}. The bound allows ${percent(X.promise(n, 0.5, e))}. Exactly one half: ${percent(X.heads(n, n / 2, 0.5))}.`;
    };
    side.append(says, choice([[0.2, "within $20\\%$"], [0.1, "within $10\\%$"], [0.05, "within $5\\%$"], [0.02, "within $2\\%$"]], e, (v) => ((e = v), draw())), slider("Tosses", 0, ns.length - 1, 1, k, (v) => ((k = v), draw())));
    box.append(side);
    draw();
  },

  curve(box) {
    let name = "corner", n = 10, at = 0.3;
    const svg = picture(box, "0 0 560 340", "A curve, a polynomial that imitates it, and the chances of the shares"), under = group(svg), says = line();
    const x = (s) => 24 + 512 * s, y = (v) => 330 - 300 * v;
    const path = (f) => `M${X.range(161).map((i) => `${x(i / 160).toFixed(1)} ${y(f(i / 160)).toFixed(1)}`).join("L")}`;
    const f = () => X.curves[name];
    const hand = grip(svg, {
      cls: "grip--you", step: 10.24, at: () => [x(at), y(X.bernstein(f(), n, at))], label: () => `The chance of heads is ${at.toFixed(2)}`,
      to: ([px]) => ((at = Math.min(1, Math.max(0, (px - 24) / 512))), draw()),
    });
    let shown = "", poly, bars = group(svg);
    const draw = () => {
      if (shown !== name + n) {
        shown = name + n;
        poly = X.range(161).map((i) => X.bernstein(f(), n, i / 160));
        under.replaceChildren();
        S("line", { x1: 24, x2: 536, y1: 330, y2: 330, class: "settle__axis" }, under);
        S("path", { d: path(f()), class: "curve__given" }, under);
        S("path", { d: `M${poly.map((v, i) => `${x(i / 160).toFixed(1)} ${y(v).toFixed(1)}`).join("L")}`, class: "settle__path" }, under);
      }
      bars.replaceChildren();
      const p = X.range(n + 1).map((k) => X.heads(n, k, at)), top = Math.max(...p);
      p.forEach((v, k) => v > top / 60 && S("line", { x1: x(k / n), x2: x(k / n), y1: 330, y2: 330 - (90 * v) / top, class: "curve__bar", "stroke-width": Math.max(2, Math.min(12, 300 / n)) }, bars));
      hand.draw();
      const worst = Math.max(...poly.map((v, i) => Math.abs(v - f()(i / 160))));
      says.textContent = `With the chance ${at.toFixed(2)} for heads, ${n} tosses pay ${X.bernstein(f(), n, at).toFixed(3)} on average. The curve has the height ${f()(at).toFixed(3)} there. The largest error anywhere is ${worst.toFixed(3)}.`;
    };
    svg.insertBefore(bars, hand);
    box.append(says, choice([["corner", "A corner"], ["stairs", "Stairs"], ["wave", "A wave"]], name, (v) => ((name = v), draw())),
      choice([[3, "3 tosses"], [10, "10"], [30, "30"], [100, "100"], [300, "300"]], n, (v) => ((n = v), draw())));
    draw();
  },

  lamps(box) {
    let kind = "one", rows;
    const D = 6, M = 24, svg = picture(box, "0 0 560 372", "Twenty-four histories of a lamp, one in each row"), says = line();
    const x = (n) => 14 + (530 * Math.log10(n)) / D;
    const draw = () => {
      const u = fresh();
      rows = X.range(M).map(() => X.flashes(kind === "one" ? X.next : X.nextSquare, 10 ** D, u));
      svg.replaceChildren();
      rows.forEach((r, i) => {
        S("line", { x1: 14, x2: 544, y1: 14 + 13.6 * i, y2: 14 + 13.6 * i, class: "settle__rule" }, svg);
        r.forEach((n) => S("circle", { cx: x(n), cy: 14 + 13.6 * i, r: 4.6, class: n > 1000 ? "lamps__late" : "lamps__early" }, svg));
      });
      for (let k = 0; k <= D; k += 2) text(svg, x(10 ** k) + (k === D ? -34 : k ? 0 : 6), 362, many(10 ** k), "settle__right");
      S("line", { x1: x(1000), x2: x(1000), y1: 4, y2: 338, class: "settle__goal" }, svg);
      const late = rows.filter((r) => r.at(-1) > 1000).length;
      says.textContent = `In ${late} of ${M} histories the lamp flashes again after minute 1000. On average a history has ${(rows.flat().length / M).toFixed(1)} flashes in a million minutes.`;
    };
    box.append(says, choice([["one", "Chance $\\frac1n$ in minute $n$"], ["square", "Chance $\\frac1{n^2}$"]], kind, (v) => ((kind = v), draw())), buttons([["New histories", draw]]));
    draw();
  },

  gates(box) {
    let e = 0.1, d;
    const K = 40, svg = picture(box, "0 0 560 300", "The share of heads between the gates"), says = line();
    const x = (n) => 14 + (532 * (Math.sqrt(n) - 1)) / (K - 1), y = (v) => 150 - 134 * Math.max(-1, Math.min(1, v / 0.3));
    const begin = () => (d = X.tosses(K * K, fresh()));
    const draw = () => {
      const bad = X.missed(d, e), late = X.range(K * K).map((i) => i + 1);
      svg.replaceChildren();
      for (let k = 1; k < K; k++) {
        const up = [], down = [];
        for (let j = 0; j <= 4; j++) {
          const n = k * k + (j * (2 * k + 1)) / 4, more = (n - k * k) / 2;
          up.push(`${x(n).toFixed(1)} ${y((d[k * k] + more) / n).toFixed(1)}`);
          down.unshift(`${x(n).toFixed(1)} ${y((d[k * k] - more) / n).toFixed(1)}`);
        }
        S("path", { d: `M${[...up, ...down].join("L")}Z`, class: "gates__funnel" }, svg);
      }
      for (let k = 1; k <= K; k++) for (const s of [1, -1]) S("line", { x1: x(k * k), x2: x(k * k), y1: y(s * e), y2: y(s * 0.3), class: bad.includes(k) ? "gates__post gates__post--bad" : "gates__post" }, svg);
      S("line", { x1: 14, x2: 546, y1: 150, y2: 150, class: "settle__goal" }, svg);
      S("path", { d: `M${late.map((n) => `${x(n).toFixed(1)} ${y(d[n] / n).toFixed(1)}`).join("L")}`, class: "settle__path" }, svg);
      says.textContent = `${K * K} tosses and ${K} gates. ${bad.length ? `${bad.length === 1 ? "One gate was" : `${bad.length} gates were`} missed, the last one after ${many(bad.at(-1) ** 2)} toss${bad.at(-1) === 1 ? "" : "es"}.` : "No gate was missed."}`;
    };
    box.append(says, choice([[0.2, "$\\varepsilon = 0.2$"], [0.1, "$\\varepsilon = 0.1$"], [0.05, "$\\varepsilon = 0.05$"], [0.03, "$\\varepsilon = 0.03$"]], e, (v) => ((e = v), draw())), buttons([["Toss again", () => (begin(), draw())]]));
    begin();
    draw();
  },

  pointer(box) {
    let angle = 0.5, list, trace, sum, u, turned = false;
    const wall = picture(box, "-280 -30 560 210", "A pointer in front of a wall"), marks = group(wall), ray = S("line", { class: "pointer__ray" }, wall);
    const P = 130, says = line(), b = board(box, "The average and the median of the hits", 5), key = el('<p class="pointer__key"><span class="pointer__average">average</span> and <span class="pointer__median">median</span></p>');
    S("line", { x1: -280, x2: 280, y1: 0, y2: 0, class: "settle__axis" }, wall);
    for (const k of [-2, -1, 0, 1, 2]) (S("line", { x1: k * P, x2: k * P, y1: -7, y2: 7, class: "settle__axis" }, wall), text(wall, k * P, -14, short(k, 0), "settle__right"));
    S("circle", { cx: 0, cy: P, r: 8, class: "pointer__pin" }, wall);
    const hand = grip(wall, {
      cls: "grip--you", step: 12, at: () => [70 * Math.sin(angle), P - 70 * Math.cos(angle)], label: () => `The pointer hits at ${short(Math.tan(angle))}`,
      to: ([x, y]) => ((angle = Math.max(-1.5, Math.min(1.5, Math.atan2(x, Math.max(1, P - y))))), (turned = true), draw()),
    });
    const begin = () => ((u = fresh()), (list = []), (trace = []), (sum = 0));
    const spin = (n) => {
      for (let i = 0; i < n && list.length < 1e5; i++) {
        const x = X.hit(u());
        list.push(x);
        sum += x;
        const m = list.length, last = trace.at(-1);
        if (!last || m >= last[0] * 1.03 || Math.abs(x) > 0.15 * m) trace.push([m, sum / m, X.median(list)]);
        angle = Math.atan(x);
      }
      turned = false;
      draw();
    };
    const draw = () => {
      const c = Math.cos(angle), far = Math.min(P / c, 290 / Math.max(1e-9, Math.abs(Math.sin(angle)))), n = list.length;
      for (const [k, v] of Object.entries({ x1: 0, y1: P, x2: far * Math.sin(angle), y2: P - far * c })) ray.setAttribute(k, v);
      hand.draw();
      marks.replaceChildren();
      list.slice(-300).forEach((v) => Math.abs(v * P) < 280 && S("line", { x1: v * P, x2: v * P, y1: 0, y2: 16, class: "pointer__hit" }, marks));
      const top = Math.max(2, Math.min(40, 1.1 * Math.max(...trace.map((t) => Math.abs(t[1])), 0))), span = [-top, top];
      b.axes(span);
      b.curve(trace.map((t) => [t[0], t[1]]), span, "");
      b.curve(trace.map((t) => [t[0], t[2]]), span, "pointer__middle");
      says.textContent = turned || !n ? `The pointer hits at ${short(Math.tan(angle))}.` : `${many(n)} ${n === 1 ? "spin" : "spins"}. Average ${short(sum / n)}, median ${short(X.median(list))}. The largest hit is ${short(list.reduce((m, v) => (Math.abs(v) > Math.abs(m) ? v : m), 0), 1)}.`;
    };
    b.svg.before(says, buttons([["One spin", () => spin(1)], ["100", () => spin(100)], ["10 000", () => spin(1e4)], ["Begin again", () => (begin(), (turned = true), draw())]]), key);
    begin();
    draw();
  },

  cut(box) {
    let e = 3, k = 0;
    const says = line(), svg = picture(box, "0 0 560 190", "Two bars: the chance that somebody is cut off, and the wobble compared with the mean"), bars = group(svg);
    const x = (v) => 14 + 532 * Math.min(1, v);
    const draw = () => {
      const f = 2 ** k, c = X.cut(10 ** e, f * 10 ** e), good = c.off < 0.2 && c.wobble < 0.2;
      bars.replaceChildren();
      [[c.off, "Chance that somebody is cut off", ""], [c.wobble, "Wobble, compared with the mean", "cut__bar--two"]].forEach(([v, name, cls], i) => {
        const y = 34 + 82 * i;
        text(bars, 14, y - 9, name, "cut__name");
        S("rect", { x: 14, y, width: 532, height: 34, class: "cut__back" }, bars);
        S("rect", { x: 14, y, width: x(v) - 14, height: 34, class: `cut__bar ${cls}` }, bars);
      });
      for (const y of [34, 116]) S("line", { x1: x(0.2), x2: x(0.2), y1: y - 2, y2: y + 40, class: "cut__limit" }, bars);
      text(bars, x(0.2), 178, "20%", "settle__right");
      const factor = f === 1 ? "as high as" : f > 1 ? `${f} times` : f === 0.5 ? "half" : `one ${{ 4: "quarter", 8: "eighth", 16: "sixteenth" }[1 / f]} of`;
      says.textContent = `The cut is ${factor} the number of friends. Cut off: ${percent(c.off)}. Wobble: ${percent(Math.min(9.99, c.wobble)).replace(/^100%|nearly 100%/, `${Math.round(100 * c.wobble)}%`)} of the mean, which is ${c.mean.toFixed(1)}. ${good ? "Both are under 20%." : ""}`;
    };
    box.append(says, slider("The cut", -4, 9, 1, k, (v) => ((k = v), draw())), choice([[3, "$1000$ friends"], [6, "$10^6$"], [12, "$10^{12}$"], [100, "$10^{100}$"]], e, (v) => ((e = v), draw())));
    draw();
  },

  quotients(box) {
    let name = "root", l;
    const b = board(box, "The averages of the quotients", 3), says = line(), first = el('<p class="quotients__list"></p>');
    const kept = {};
    const draw = () => {
      l = name === "random" ? X.numbers.random(fresh()) : (kept[name] ??= X.numbers[name]());
      const a = X.averages(l), top = 1.12 * Math.max(4, ...a), big = Math.max(...l);
      b.axes([0, top]);
      b.curve(a.map((v, i) => [i + 1, v]), [0, top], "");
      first.textContent = `${l.slice(0, 16).join(", ")}, …`;
      says.textContent = `After ${many(l.length)} quotients the average is ${short(a.at(-1))}. The largest quotient is ${many(big)}${big > 2 ? `, at place ${l.indexOf(big) + 1}` : ""}.`;
    };
    box.append(first, says, choice([["root", "$\\sqrt2 - 1$"], ["e", "$e - 2$"], ["pi", "$\\pi - 3$"], ["cube", "$\\sqrt[3]2 - 1$"]], name, (v) => ((name = v), draw())),
      buttons([["A number at random", () => ((name = "random"), box.querySelectorAll('[aria-pressed="true"]').forEach((n) => n.setAttribute("aria-pressed", "false")), draw())]]));
    draw();
  },
};
