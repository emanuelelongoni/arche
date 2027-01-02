// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const push = (node, label, act) => (press(node, label, act), node);
const round = (cx, cy, r, i, n) => [cx + r * Math.sin((2 * Math.PI * i) / n), cy - r * Math.cos((2 * Math.PI * i) / n)];
const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;
const list = (s) => `$${s.join(" + ")}$`;
// an arrow between two places of a round picture, bent a little so that two opposite ones stay apart
const arrow = (to, a, b, r, cls = "way") => {
  const l = Math.hypot(b[0] - a[0], b[1] - a[1]), e = [(b[0] - a[0]) / l, (b[1] - a[1]) / l], n = [-e[1], e[0]], w = Math.min(26, l / 7);
  const p = [a[0] + r * e[0] + 7 * n[0], a[1] + r * e[1] + 7 * n[1]], q = [b[0] - (r + 11) * e[0] + 7 * n[0], b[1] - (r + 11) * e[1] + 7 * n[1]], m = [(a[0] + b[0]) / 2 + w * n[0], (a[1] + b[1]) / 2 + w * n[1]];
  S("path", { d: `M${p}Q${m} ${q}`, class: cls }, to);
  const f = Math.hypot(q[0] - m[0], q[1] - m[1]), d = [(q[0] - m[0]) / f, (q[1] - m[1]) / f];
  S("polygon", { points: [[q[0] + 13 * d[0], q[1] + 13 * d[1]], [q[0] - 7 * d[1], q[1] + 7 * d[0]], [q[0] + 7 * d[1], q[1] - 7 * d[0]]].map((v) => v.map((z) => z.toFixed(1)).join()).join(" "), class: "tip" }, to);
};
const shuffled = (n) => { const p = X.same(n); for (let i = n - 1; i; i--) { const j = Math.floor(Math.random() * (i + 1)); [p[i], p[j]] = [p[j], p[i]]; } return p; };
// choose two of the things one after the other
const pairs = (act) => { let first = null; return { get first() { return first; }, press(i, draw) { if (first === null) first = i; else { const f = first; first = null; if (f !== i) act(f, i); } draw(); }, clear() { first = null; } }; };

export const pieces = {
  ladder(box) {
    const L = 9, on = new Set(["0,1", "2,3", "4,0"]);
    const svg = used(box, "0 0 420 460", "Five upright lines with places for rungs between them"), says = line(), x = (i) => 50 + 80 * i, y = (l) => 70 + 40 * l;
    for (let i = 0; i < 5; i++) S("path", { d: `M${x(i)} 42V418`, class: "post" }, svg), word(svg, [x(i), 30], "ABCDE"[i]);
    const ends = X.same(5).map((i) => word(svg, [x(i), 446], "", "tag tag--you"));
    const marks = [];
    for (let l = 0; l < L; l++) for (let i = 0; i < 4; i++) {
      const g = group(svg), k = `${l},${i}`;
      S("rect", { x: x(i) + 5, y: y(l) - 18, width: 70, height: 36, class: "field" }, g);
      const r = S("path", { d: `M${x(i)} ${y(l)}H${x(i + 1)}`, class: "rung" }, g);
      push(g, `Height ${l + 1}, between line ${i + 1} and line ${i + 2}`, () => { if (on.has(k)) on.delete(k); else on.delete(`${l},${i - 1}`), on.delete(`${l},${i + 1}`), on.add(k); draw(); });
      marks.push([k, g, r]);
    }
    const draw = () => {
      marks.forEach(([k, g, r]) => (g.setAttribute("aria-pressed", on.has(k)), r.setAttribute("class", `rung${on.has(k) ? " rung--on" : ""}`)));
      const row = X.walk(5, marks.filter(([k]) => on.has(k)).map(([k]) => +k.split(",")[1]));
      row.forEach((v, i) => (ends[i].textContent = "ABCDE"[v]));
      say(says, `${many(on.size, "rung", "rungs")}. From left to right arrive ${row.map((v) => "ABCDE"[v]).join(", ")}.`);
    };
    box.append(says, buttons([["Take all rungs away", () => (on.clear(), draw())]]));
    draw();
  },

  swaps(box) {
    let p = [3, 5, 6, 0, 4, 7, 2, 1], made = 0;
    const svg = used(box, "0 0 420 420", "Eight places and arrows to where their cards belong"), says = line(), under = group(svg);
    const two = pairs((a, b) => (([p[a], p[b]] = [p[b], p[a]]), made++));
    const spots = p.map((_, i) => { const [cx, cy] = round(210, 210, 165, i, 8), g = group(svg), c = S("circle", { cx, cy, r: 27, class: "spot" }, g); word(g, [cx, cy + 7], i + 1); return push(Object.assign(g, { c }), `Place ${i + 1}`, () => two.press(i, draw)); });
    const draw = () => {
      under.replaceChildren();
      p.forEach((j, i) => i !== j && arrow(under, round(210, 210, 165, i, 8), round(210, 210, 165, j, 8), 27));
      spots.forEach((g, i) => g.c.setAttribute("class", `spot${two.first === i ? " spot--first" : p[i] === i ? " spot--home" : ""}`));
      const r = X.rings(p).length;
      say(says, `${many(made, "swap", "swaps")} made. ${many(r, "ring", "rings")}.${r === 8 ? " All cards are home." : ""}`);
    };
    box.append(says, buttons([["Shuffle", () => { do p = shuffled(8); while (X.rings(p).length > 4); made = 0; two.clear(); draw(); }]]));
    draw();
  },

  tree(box) {
    const n = 5;
    let p = X.same(n), done = [];
    const svg = used(box, "0 0 420 420", "Five points and the swaps between them"), says = line(), under = group(svg), at = (i) => round(210, 218, 160, i, n);
    const two = pairs((a, b) => { if (done.length < 4) (p = X.then(p, X.swap(n, a, b))), done.push([a, b]); });
    const spots = p.map((_, i) => { const [cx, cy] = at(i), g = group(svg), c = S("circle", { cx, cy, r: 27, class: "spot" }, g); word(g, [cx, cy + 7], i + 1); return push(Object.assign(g, { c }), `Point ${i + 1}`, () => two.press(i, draw)); });
    const draw = () => {
      under.replaceChildren();
      done.forEach(([a, b], k) => { const [u, v] = [at(a), at(b)], t = done.slice(0, k).filter((e) => e.includes(a) && e.includes(b)).length, m = u.map((z, i) => z * (0.5 - 0.15 * t) + v[i] * (0.5 + 0.15 * t)); S("path", { d: `M${u}L${v}`, class: "link" }, under); S("circle", { cx: m[0], cy: m[1], r: 15, class: "plate" }, under); word(under, [m[0], m[1] + 6], k + 1, "tag tag--you"); });
      spots.forEach((g, i) => g.c.setAttribute("class", `spot${two.first === i ? " spot--first" : ""}`));
      say(says, `${many(done.length, "swap", "swaps")}. Rings: $${X.rings(p).map((r) => (r.length > 1 ? r.map((i) => i + 1).join(" \\to ") : r[0] + 1)).join(",\\ ")}$.`);
    };
    box.append(says, buttons([["Begin again", () => ((p = X.same(n)), (done = []), two.clear(), draw())]]));
    draw();
  },

  minds(box) {
    let k = 2, held, past, note = "";
    const names = () => [...X.same(k).map((i) => String(i + 1)), "X", "Y"];
    const says = line(), row = el('<div class="bodies"></div>'), more = el('<p class="quiet"></p>');
    const id = (a, b) => [a, b].sort().join("");
    const two = pairs((a, b) => { const N = names(), t = id(N[a], N[b]); if (past.has(t)) return void (note = ` The pair ${N[a]}, ${N[b]} has been used.`); past.add(t); [held[a], held[b]] = [held[b], held[a]]; });
    const begin = () => { held = X.same(k + 2); for (let i = 0; i < k; i++) held[i] = (i + k - 1) % k; past = new Set(X.same(k - 1).map((i) => id("1", String(i + 2)))); note = ""; two.clear(); draw(); };
    const draw = () => {
      const N = names(), home = held.every((v, i) => v === i);
      row.replaceChildren(...N.map((b, i) => { const e = el(`<button type="button" class="${two.first === i ? "is-first" : held[i] === i ? "is-home" : ""}"><span>body ${b}</span><b>${N[held[i]]}</b><span>mind</span></button>`); e.setAttribute("aria-label", `Body ${b} holds the mind ${N[held[i]]}`); e.addEventListener("click", () => { note = ""; two.press(i, draw); row.children[i].focus(); }); return e; }));
      say(says, `${home ? "Everybody is home." : `${many(held.filter((v, i) => v !== i).length, "mind is", "minds are")} in a wrong body.`}${note}`);
      say(more, `Pairs used: ${[...past].map((t) => t.split("").join("–")).join(", ")}.`);
    };
    box.append(says, row, more, buttons([["Begin again", () => begin()]]), caption("People in the ring"), choice([2, 3, 4].map((v) => [v, `$${v}$`]), k, (v) => ((k = v), begin())));
    begin();
  },

  rounds(box) {
    const n = 7, turn = X.same(n).map((i) => (i + 1) % n);
    let u = X.same(n);
    const svg = used(box, "0 0 420 420", "Seven places on a ring and the pairs of the first round"), says = line(), under = group(svg), at = (i) => round(210, 215, 160, i, n);
    const two = pairs((a, b) => { const was = u[a] === b; for (const x of [a, b]) { const y = u[x]; u[x] = x; u[y] = y; } if (!was) (u[a] = b), (u[b] = a); });
    const spots = turn.map((_, i) => { const [cx, cy] = at(i), g = group(svg), c = S("circle", { cx, cy, r: 27, class: "spot" }, g); word(g, [cx, cy + 7], i); return push(Object.assign(g, { c }), `Place ${i}`, () => two.press(i, draw)); });
    const draw = () => {
      under.replaceChildren();
      turn.forEach((j, i) => arrow(under, at(i), at(j), 27, "way way--pale"));
      u.forEach((j, i) => i < j && S("path", { d: `M${at(i)}L${at(j)}`, class: "link" }, under));
      spots.forEach((g, i) => g.c.setAttribute("class", `spot${two.first === i ? " spot--first" : u[i] !== i ? " spot--home" : ""}`));
      const s = X.shape(X.then(X.back(u), turn));
      say(says, `Shape of what is left: ${list(s)}.${s[0] <= 2 ? " One more round is enough." : ""}`);
    };
    box.append(says, buttons([["Take all pairs away", () => ((u = X.same(n)), two.clear(), draw())]]));
    draw();
  },

  double(box) {
    let s = [6, 3];
    const svg = used(box, "0 0 840 300", "The rings of a shuffle and the rings of its double"), says = line(), body = group(svg), more = el('<p class="quiet"></p>');
    const rings = (l, x0) => {
      const box = 400 / Math.max(3, Math.ceil(Math.sqrt(l.length * 1.6))), per = Math.floor(400 / box), rows = Math.ceil(l.length / per);
      l.forEach((k, i) => { const cx = x0 + box * ((i % per) + 0.5), cy = 160 + box * (Math.floor(i / per) - (rows - 1) / 2), r = Math.min(box, 120) * 0.36 * Math.sqrt(k / 12 + 0.4); if (k > 1) S("circle", { cx, cy, r, class: "hoop" }, body); for (let j = 0; j < k; j++) { const [x, y] = round(cx, cy, k > 1 ? r : 0, j, k); S("circle", { cx: x, cy: y, r: 6.5, class: "bead" }, body); } });
    };
    const draw = () => {
      body.replaceChildren();
      word(body, [205, 24], "once"), word(body, [635, 24], "twice"), S("path", { d: "M420 30V290", class: "wall" }, body);
      rings(s, 5), rings(X.double(s), 435);
      say(says, s.length ? `Once: ${list(s)}. Twice: ${list(X.double(s))}.` : "No ring yet.");
      say(more, `Things so far: $${s.reduce((a, b) => a + b, 0)}$ of at most $24$.`);
    };
    box.append(says, more, caption("Add a ring of length"), buttons([1, 2, 3, 4, 5, 6, 7, 8].map((l) => [String(l), () => { if (s.reduce((a, b) => a + b, l) <= 24 && s.length < 12) s = [...s, l].sort((a, b) => b - a); draw(); }])), buttons([["Take all away", () => ((s = []), draw())]]));
    draw();
  },

  six(box) {
    let p = X.same(6);
    const says = line(), players = el('<div class="players"></div>'), table = el('<div class="plans"></div>'), LET = "ABCDEF";
    const two = pairs((a, b) => (p = X.swap(6, a, b)));
    const draw = () => {
      const g = X.act(p), moved = p.flatMap((j, i) => (i < j ? [[i, j]] : []))[0];
      players.replaceChildren(...X.same(6).map((i) => { const e = el(`<button type="button" class="${two.first === i ? "is-first" : moved?.includes(i) && two.first === null ? "is-home" : ""}">${i + 1}</button>`); e.setAttribute("aria-label", `Player ${i + 1}`); e.addEventListener("click", () => { two.press(i, draw); players.children[i].focus(); }); return e; }));
      table.replaceChildren(...X.SCHEDULES.map((s, i) => el(`<div><b>${LET[i]}${moved ? ` → ${LET[g[i]]}` : ""}</b>${s.map((r) => `<span>${r.map((m) => m.map((x) => x + 1).join("")).join(" ")}</span>`).join("")}</div>`)));
      say(says, moved ? `Players $${moved[0] + 1}$ and $${moved[1] + 1}$ trade their names.` : "Six schedules with five rounds each. A game is written with two digits.");
    };
    box.append(says, players, table);
    draw();
  },
};
