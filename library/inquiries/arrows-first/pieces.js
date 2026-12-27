// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, inline, el, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const { range } = X;
/** Draw again, and give the focus back to the thing in the same place. */
const keep = (box, redraw) => {
  const all = () => [...box.querySelectorAll("button,[role=button],input")], at = all().indexOf(focused(box));
  redraw();
  if (at >= 0) all()[at]?.focus({ preventScroll: true });
};
const ringAt = (n, r = 78, turn = -Math.PI / 2) => range(n).map((i) => (n === 1 ? [0, 0] : [r * Math.cos(turn + (2 * Math.PI * i) / n), r * Math.sin(turn + (2 * Math.PI * i) / n)]));
const squareAt = [[-60, -60], [60, -60], [60, 60], [-60, 60]];
/** A net as a picture. `cls(i)` names the class of a point, `name(i)` what is written in it, `act(i)` makes it a button. */
const draw = (G, { at = ringAt(G.n), size = 100, dot = 9, cls = () => "", name, act, label = "", say = (i) => `Point ${i + 1}`, on = () => false } = {}) => {
  const svg = S("svg", { viewBox: `${-size} ${-size} ${2 * size} ${2 * size}`, class: "af-net", role: act ? "group" : "img", "aria-label": label });
  for (const [a, b] of G.lines)
    if (a === b) {
      const [x, y] = at[a], l = Math.hypot(x, y) || 1, [ux, uy] = G.n === 1 ? [0, -1] : [x / l, y / l], k = dot * 1.5;
      S("circle", { cx: x + ux * k, cy: y + uy * k, r: k, class: "af-loop" }, svg);
    } else S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: `af-line${on(a, b) ? " af-on" : ""}` }, svg);
  range(G.n).forEach((i) => {
    const g = S("g", { class: `af-point ${cls(i)}`, transform: `translate(${at[i][0]} ${at[i][1]})` }, svg);
    if (act) S("circle", { r: dot + 12, class: "af-far" }, g);
    S("circle", { r: dot }, g);
    if (name) S("text", { "text-anchor": "middle", dy: ".35em" }, g).textContent = name(i);
    if (act) press(g, say(i), () => act(i));
  });
  return svg;
};
const small = (G) => draw(G, { at: G.n === 4 ? squareAt : G.n === 2 ? [[-55, 0], [55, 0]] : ringAt(G.n, 62), dot: 13, size: 86 });
const card = (picture, text, name, act, cls = "") => {
  const b = el(act ? `<button type="button" class="af-card ${cls}"></button>` : `<div class="af-card ${cls}"></div>`);
  if (act) b.setAttribute("aria-label", name), b.addEventListener("click", act);
  b.append(picture, el(`<span>${text}</span>`));
  return b;
};
const starAt = [[0, 0], [0, -62], [54, 40], [-54, 40]];

export const pieces = {
  hidden(box) {
    const K = X.kinds(4), T = Object.entries(X.tests), says = line(), top = el('<div class="af-row af-tests"></div>'), low = el('<div class="af-row af-kinds"></div>');
    let secret, told, out, last;
    const begin = () => ((secret = Math.floor(Math.random() * K.length)), (told = {}), (out = new Set()), (last = ""), show());
    const fits = (i) => Object.entries(told).every(([k, n]) => X.count(X.tests[k], K[i]) === n);
    const pick = (i) => {
      const n = Object.keys(told).length;
      if (i === secret) last = `Yes, that is the net in the box. You asked ${many(n, "question", "questions")}.${range(K.length).filter(fits).length > 1 ? " There was some luck in it, because other nets give the same answers." : ""}`;
      else {
        out.add(i);
        const bad = Object.keys(told).find((k) => X.count(X.tests[k], K[i]) !== told[k]);
        last = bad ? `No. With this net the answer for the ${bad} would have been ${X.count(X.tests[bad], K[i])}, not ${told[bad]}.` : n ? "No. It would have given the same answers, but it is another net." : "No. Better ask something first.";
      }
      keep(box, show);
    };
    const show = () => {
      top.replaceChildren(...T.map(([k, t]) => card(k === "star" ? draw(t, { at: starAt, dot: 13, size: 86 }) : small(t), `${k}<b>${told[k] ?? "?"}</b>`, `Ask with the ${k}${k in told ? `: ${told[k]} maps` : ""}`, () => ((told[k] = X.count(t, K[secret])), (last = `There ${told[k] === 1 ? "is 1 map" : `are ${told[k]} maps`} from the ${k} into the net in the box.`), keep(box, show)), k in told ? "af-told" : "")));
      low.replaceChildren(...K.map((G, i) => card(small(G), "", `Net ${i + 1} with ${many(G.lines.length, "line", "lines")}`, () => pick(i), out.has(i) ? "af-out" : "")));
      says.textContent = last || "Ask with one of the six tests.";
    };
    box.append(says, top, low, buttons([["Another box", begin]]));
    begin();
  },

  groups(box) {
    const G = { n: 5, lines: [[0, 1], [1, 2], [2, 3], [3, 0], [0, 4], [1, 4]] }, gAt = [[-45, -10], [45, -10], [45, 70], [-45, 70], [0, -75]];
    const T = { hook: ["The hook", X.path(3), [[-65, 30], [0, -40], [65, 30]]], path: ["Path of four", X.path(4), [[-75, 30], [-25, -30], [25, 30], [75, -30]]], square: ["Square", X.ring(4), squareAt], star: ["Star", X.star(3), starAt] };
    const says = line(), nets = el('<div class="af-row af-two"></div>'), list = el('<div class="af-row af-found"></div>');
    let key = "path", g, found;
    const load = (k) => ((key = k), (g = range(T[k][1].n)), (found = [String(g)]), show());
    const turn = (i) => {
      const t = T[key][1], h = [...g], used = Math.max(...h) + 1;
      for (let s = 0; s <= used; s++) {
        h[i] = (h[i] + 1) % Math.max(t.n, used);
        const m = X.tidy(h);
        if (String(m) !== String(g) && t.lines.every(([a, b]) => m[a] !== m[b])) {
          g = m;
          break;
        }
      }
      if (!found.includes(String(g))) found.push(String(g));
      keep(box, show);
    };
    const show = () => {
      const [, t, at] = T[key], all = X.loose(t), sum = found.reduce((s, f) => s + X.count(X.grouped(t, f.split(",").map(Number)), G, true), 0), total = X.count(t, G);
      nets.replaceChildren(draw(t, { at, dot: 16, cls: (i) => `af-g${g[i]}`, act: turn, label: "The test", say: (i) => `Point ${i + 1} of the test, group ${g[i] + 1}` }), draw(G, { at: gAt, label: "A net with five points and six lines" }));
      list.replaceChildren(...range(5).map((j) => {
        if (!found[j]) return el('<div class="af-card af-empty"></div>');
        const h = found[j].split(",").map(Number), q = X.grouped(t, h);
        return card(draw(q, { at: q.n === 4 && key === "path" ? at : q.n === 4 && key === "square" ? squareAt : q.n === 4 ? starAt : q.n === 2 ? [[-55, 0], [55, 0]] : ringAt(q.n, 62), dot: 16, size: 96, cls: (i) => `af-g${i}` }), `<b>${X.count(q, G, true)}</b>`, "", null, String(g) === found[j] ? "af-told" : "");
      }));
      says.textContent = found.length === all.length ? `These are all ${all.length} groupings. Together there are ${sum} faithful maps, and that is the number of all maps from the test, ${total}.` : `You have found ${many(found.length, "grouping", "groupings")}, with ${sum} faithful maps together. The test has ${total} maps, so ${total - sum} are missing.`;
    };
    box.append(says, nets, list, choice(Object.entries(T).map(([k, v]) => [k, v[0]]), key, load));
    load(key);
  },

  product(box) {
    const N = { three: ["Triangle", X.ring(3)], four: ["Square", X.ring(4)], five: ["Ring of five", X.ring(5)], six: ["Ring of six", X.ring(6)], two: ["Two triangles", X.beside(X.ring(3), X.ring(3))] };
    const says = line(), place = el('<div class="af-row af-wide"></div>');
    let key = "three", first;
    const load = (k) => ((key = k), (first = []), show());
    const show = () => {
      const G = N[key][1], P = X.product(G, X.path(2)), n = G.n, rounds = first.map((v) => X.round(P, v)), of = (i) => rounds.findIndex((r) => r.includes(i));
      const at = range(P.n).map((i) => [(Math.floor(i / 2) - (n - 1) / 2) * 50, i % 2 ? 62 : -62]);
      const left = draw(P, { at, size: 155, dot: 14, cls: (i) => (of(i) < 0 ? "" : `af-g${of(i)}`), name: (i) => String(Math.floor(i / 2) + 1), on: (a) => of(a) >= 0, label: `The product of the net ${N[key][0]} with the line`, say: (i) => `Point ${Math.floor(i / 2) + 1}, ${i % 2 ? "lower" : "upper"} row`, act: (i) => (of(i) < 0 && first.push(i), keep(box, show)) });
      left.setAttribute("viewBox", "-155 -95 310 190");
      const right = S("svg", { viewBox: "-155 -95 310 190", class: "af-net", role: "img", "aria-label": "The rings that have walked out" });
      rounds.forEach((r, k) => {
        const c = rounds.length === 1 ? 0 : k ? 78 : -78, R = rounds.length === 1 ? 72 : 55, p = ringAt(r.length, R).map(([x, y]) => [x + c, y]);
        r.forEach((_, i) => S("line", { x1: p[i][0], y1: p[i][1], x2: p[(i + 1) % r.length][0], y2: p[(i + 1) % r.length][1], class: "af-line af-on" }, right));
        r.forEach((v, i) => {
          const g = S("g", { class: `af-point af-g${k}`, transform: `translate(${p[i][0]} ${p[i][1]})` }, right);
          S("circle", { r: 14 }, g);
          S("text", { "text-anchor": "middle", dy: ".35em" }, g).textContent = Math.floor(v / 2) + 1;
        });
      });
      place.replaceChildren(left, right);
      const seen = rounds.reduce((s, r) => s + r.length, 0);
      says.textContent = !first.length ? "Press a point of the product." : `${rounds.length === 1 ? `A ring of ${rounds[0].length} points` : `Rings of ${rounds.map((r) => r.length).join(" and ")} points`}. ${seen === P.n ? "That is the whole product." : `${P.n - seen} points are left.`}`;
    };
    box.append(says, place, choice(Object.entries(N).map(([k, v]) => [k, v[0]]), key, load));
    load(key);
  },

  who(box) {
    let key = "three", n = 2, lines = [], from = null;
    const says = line(), net = el('<div class="af-build"></div>'), list = el('<div class="af-row af-tests"></div>'), ask = el('<p class="af-ask"></p>');
    const hit = (i) => {
      if (from == null) from = i;
      else {
        const l = [Math.min(from, i), Math.max(from, i)], k = lines.findIndex((m) => String(m) === String(l));
        k < 0 ? lines.push(l) : lines.splice(k, 1);
        from = null;
      }
      keep(box, show);
    };
    const show = () => {
      const G = { n, lines }, q = X.questions[key];
      ask.textContent = `In how many ways can one ${q.says}?`;
      net.replaceChildren(draw(G, { at: ringAt(n, 62, n === 2 ? Math.PI : n === 4 ? -0.75 * Math.PI : -Math.PI / 2), dot: 15, size: 125, act: hit, label: "Your net", name: (i) => String(i + 1), cls: (i) => (i === from ? "af-held" : "") }));
      const rows = Object.entries(X.asked).map(([, t]) => [t, q.f(t), X.count(t, G)]), bad = rows.filter(([, a, b]) => a !== b).length;
      list.replaceChildren(...rows.map(([t, a, b]) => card(small(t), `wanted ${a}<b>${b}</b>`, "", null, a === b ? "af-told" : "")));
      says.textContent = from != null ? `Point ${from + 1} is chosen. Press another point for a line, or the same one for a loop.` : bad ? `${many(6 - bad, "number is", "numbers are")} right, and ${bad} ${bad === 1 ? "is" : "are"} not.` : "Your net gives the right number for all six tests.";
    };
    const size = choice([1, 2, 3, 4].map((k) => [k, many(k, "point", "points")]), n, (k) => ((n = k), (lines = lines.filter((l) => l[1] < k)), (from = null), show()));
    box.append(ask, says, net, list, size, choice(Object.entries(X.questions).map(([k, v]) => [k, v.name]), key, (k) => ((key = k), show())));
    show();
  },

  oracle(box) {
    const gAt = squareAt, hAt = [[-70, -45], [-70, 45], [0, 0], [70, -45], [70, 45]], names = ["a", "b", "c"], parts = { a: [0], b: [1], c: [2], ab: [0, 1], bc: [1, 2] };
    const says = line(), nets = el('<div class="af-row af-two"></div>');
    let key = "first", walk = [0, 1, 2], next = 0, part = null, caught = false;
    const g = X.table(X.from), put = (i) => {
      if (next === 0) (walk = [i]), (next = 1);
      else if (g[walk[next - 1]][i]) walk.push(i), (next = (next + 1) % 3);
      else return (says.textContent = `Point ${i + 1} is not joined to point ${walk[next - 1] + 1}.`);
      part = null;
      keep(box, show);
    };
    const mark = (list, who) => (i) => who.filter((_, k) => list[k] === i).join("");
    const show = () => {
      const T = X.translators[key], full = walk.length === 3, y = full ? T(walk) : [], p = part && parts[part], z = p && full ? T(p.map((k) => walk[k])) : null;
      const inWalk = (w) => (a, b) => w.some((v, k) => k && ((w[k - 1] === a && v === b) || (w[k - 1] === b && v === a)));
      const left = draw(X.from, { at: gAt, dot: 13, size: 122, act: put, on: inWalk(walk), cls: (i) => (walk.includes(i) ? "af-g0" : ""), name: (i) => String(i + 1), label: "The left net" });
      const right = draw(X.into, { at: hAt, dot: 13, size: 122, on: inWalk(y), cls: (i) => (y.includes(i) ? "af-g0" : ""), name: (i) => String(i + 1), label: "The right net" });
      const write = (svg, at, w) => at.forEach(([x, yy], i) => {
        const t = mark(w, names)(i);
        if (t) S("text", { x: x * 1.38, y: yy * 1.38 + (yy === 0 ? 34 : 0), "text-anchor": "middle", dy: ".35em", class: "af-letter" }, svg).textContent = t;
      });
      write(left, gAt, walk);
      write(right, hAt, y);
      nets.replaceChildren(left, right);
      row.querySelectorAll("button").forEach((b, i) => (b.setAttribute("aria-pressed", Object.keys(parts)[i] === part), (b.disabled = !full)));
      if (!full) return (says.textContent = `The walk begins ${walk.map((v) => v + 1).join(", ")}. Press a neighbour for ${names[walk.length]}.`);
      const whole = `The walk ${walk.map((v) => v + 1).join(", ")} is translated as ${y.map((v) => v + 1).join(", ")}.`;
      if (!p) return (says.textContent = whole);
      const inside = p.map((k) => y[k]), ok = String(inside) === String(z);
      says.textContent = `${whole} In it ${part.split("").join(" and ")} ${p.length > 1 ? "go" : "goes"} to ${inside.map((v) => v + 1).join(", ")}. Asked for this part alone, the dictionary says ${z.map((v) => v + 1).join(", ")}. ${ok ? "That fits." : "That does not fit."}`;
    };
    const row = buttons(Object.keys(parts).map((k) => [`Part ${k}`, () => ((part = k), show())]));
    box.append(says, nets, row, choice([["first", "First dictionary"], ["second", "Second"], ["third", "Third"]], key, (k) => ((key = k), (part = null), show())));
    show();
  },

  worlds(box) {
    let i = 0, m = 3, eps = false;
    const says = line(), place = el('<div class="af-worlds"></div>');
    const word = ([a, b]) => (b === 0 ? `${a}` : `${a ? `${a} + ` : ""}${b === 1 ? "" : b}ε`);
    const list = (s, w) => (!s.length ? "no solution" : s.length === w.size && s.length > 6 ? `all ${s.length} numbers` : s.length > 12 ? `${s.slice(0, 11).map(word).join(", ")}, … (${s.length} in all)` : s.map(word).join(", "));
    const show = () => {
      const w = X.world(m, eps), s = X.pairs[i].of.map((l) => X.solutions(l, w)), [a, b] = s.map(String);
      place.replaceChildren(...X.pairs[i].says.map((t, k) => el(`<div><p class="af-eq">${inline(t)}</p><p class="af-sol">${list(s[k], w)}</p></div>`)));
      says.textContent = `${m === 1 ? "With m = 1 there is only the number 0, and 1 = 0." : `The world has ${w.size} numbers.`} ${a === b ? "Seen from here, the two sides have the same solutions." : "This world tells them apart."}`;
    };
    const change = choice([[false, "Remainders only"], [true, "With $\\varepsilon$, where $\\varepsilon^2 = 0$"]], eps, (v) => ((eps = v), show()));
    const s = slider("$m$", 1, 16, 1, m, (v) => ((m = v), (count.textContent = v), show())), count = el(`<output>${m}</output>`);
    s.append(count);
    box.append(choice(range(5).map((k) => [k, `Pair ${k + 1}`]), i, (k) => ((i = k), show())), says, place, s, change);
    show();
  },

  rounds(box) {
    const START = () => [X.path(6), { n: 6, lines: [[0, 1], [1, 2], [2, 3], [3, 4], [1, 5]] }];
    const FINE = () => [X.ring(6), X.beside(X.ring(3), X.ring(3))];
    let nets = START(), k = 0, from = null;
    const says = line(), place = el('<div class="af-row af-two"></div>'), at = ringAt(6, 72);
    const stage = () => {
      let c = nets.map((G) => Array(G.n).fill(0));
      for (let r = 0; r < k; r++) c = X.finer(nets, c);
      return c;
    };
    const hit = (w, i) => {
      if (from?.[0] === w && from[1] !== i) {
        const l = [Math.min(from[1], i), Math.max(from[1], i)], G = nets[w], j = G.lines.findIndex(([a, b]) => Math.min(a, b) === l[0] && Math.max(a, b) === l[1]);
        nets[w] = { n: 6, lines: j < 0 ? [...G.lines, l] : G.lines.filter((_, x) => x !== j) };
        from = null;
        k = 0;
      } else from = from?.[0] === w ? null : [w, i];
      keep(box, show);
    };
    const show = () => {
      const c = stage(), n = new Set(c.flat()).size;
      place.replaceChildren(...nets.map((G, w) => {
        const d = el('<div class="af-net-box"></div>');
        d.append(draw(G, { at, dot: 13, size: 100, act: (i) => hit(w, i), cls: (i) => `af-g${c[w][i]}${from?.[0] === w && from[1] === i ? " af-held" : ""}`, name: (i) => String(c[w][i] + 1), label: w ? "Second net" : "First net", say: (i) => `${w ? "Second" : "First"} net, point ${i + 1}, colour ${c[w][i] + 1}` }), el(`<p class="af-tally">${range(n).map((x) => `<span><i class="af-g${x}"></i>${c[w].filter((y) => y === x).length}</span>`).join("")}</p>`));
        return d;
      }));
      const equal = X.alike(c), next = X.finer(nets, c), done = new Set(next.flat()).size === n;
      says.textContent = from ? "Press another point of the same net, to draw a line or to take it away." : !equal ? `After ${many(k, "round", "rounds")} the colours tell the nets apart.` : k === 0 ? "At the beginning all points have the same colour." : done ? `After ${many(k, "round", "rounds")} nothing changes any more, and the colours are the same. ${X.same(...nets) ? "And the nets are the same." : "But the nets are different."}` : `After ${many(k, "round", "rounds")} each colour occurs equally often in both.`;
    };
    box.append(says, place, buttons([["Next round", () => (k < 6 && k++, (from = null), show())], ["Back to one colour", () => ((k = 0), (from = null), show())], ["The first pair", () => ((nets = START()), (k = 0), (from = null), show())], ["Clear both", () => ((nets = [{ n: 6, lines: [] }, { n: 6, lines: [] }]), (k = 0), (from = null), show())]]));
    show();
  },
};
