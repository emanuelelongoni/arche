// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group, calm } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const list = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a[a.length - 1]}`);

export const pieces = {
  sheets(box) {
    const H = 8, W = X.wide * 2 * H, OUT = 14, canvas = el(`<canvas width="${W + OUT * H}" height="${X.high * 2 * H}" role="img"></canvas>`), g = canvas.getContext("2d");
    let mode = "one", show = "both", off = OUT, a, b;
    const says = line();
    const make = () => {
      const m = X.mask();
      [a, b] = mode === "one" ? [m, X.cover(m, X.drawn.heart)] : [X.cover(m, X.drawn.heart), X.cover(m, X.drawn.no)];
    };
    const sheet = (s, x0) => s.forEach((r, y) => r.forEach((k, x) => g.fillRect(x0 + (2 * x + k) * H, y * 2 * H, H, 2 * H)));
    const draw = () => {
      g.clearRect(0, 0, canvas.width, canvas.height);
      g.fillStyle = "#0f1720";
      if (show !== "second") sheet(a, 0);
      if (show !== "first") sheet(b, show === "both" ? off * H : 0);
      const both = show === "both", seen = both && !off;
      move.querySelector("input").disabled = !both;
      const words = !both ? `The ${show} sheet alone. Every field was tossed, or turned round after a toss.` : !seen ? `The second sheet lies ${off / 2 === 1 ? "one field" : `${off / 2} fields`} too far to the right.` : mode === "one" ? "Exactly on each other. Where both have the same black half, light comes through." : "Neither sheet is the mask. Still they show where the two pictures differ, a heart and a word.";
      says.textContent = words;
      canvas.setAttribute("aria-label", seen ? (mode === "one" ? "A dark heart in grey noise" : "A dark heart with the word NO in it, where the two differ") : "Noise");
    };
    const move = slider("Push the second sheet", 0, OUT, 1, 0, (v) => ((off = OUT - v), draw()));
    const reset = () => ((off = OUT), (move.querySelector("input").value = 0), make(), draw());
    box.append(canvas, says, move, choice([["both", "Both sheets"], ["first", "First alone"], ["second", "Second alone"]], show, (v) => ((show = v), draw())), choice([["one", "A mask and a picture"], ["two", "One mask for two pictures"]], mode, (v) => ((mode = v), reset())), buttons([["Toss anew", () => (make(), draw())]]));
    make();
    draw();
  },

  shares(box) {
    let k = 2, c, open, way;
    const svg = picture(box, "0 0 640 420", "The shares of five people, and the heights over 0"), says = line();
    svg.removeAttribute("role");
    const px = (x) => 150 + x * 92, py = (y) => 375 - y * 33;
    const people = buttons(range(5).map((i) => [`Person ${i + 1}`, () => ((open = open.includes(i + 1) ? open.filter((x) => x !== i + 1) : [...open, i + 1]), (way = null), draw())]));
    const draw = () => {
      const known = open.map((x) => [x, X.at(c, x)]), by = X.fits(k, known), n = by.map((l) => l.length), sure = n.filter(Boolean).length === 1;
      svg.replaceChildren();
      for (const y of range(11)) S("line", { x1: px(0), x2: px(5), y1: py(y), y2: py(y), class: "axis" }, svg);
      for (const x of range(6)) text(svg, px(x) - 5, 408, "small", x);
      const shown = way === null || !by[way].length ? null : by[way][X.any(by[way].length)];
      if (shown) range(6).forEach((x) => S("circle", { cx: px(x), cy: py(X.at(shown, x)), r: 13, class: "ss-way" }, svg));
      for (const y of range(11)) {
        const g = group(svg);
        S("rect", { x: 0, y: py(y) - 15, width: px(0) - 16, height: 30, class: "ss-hit" }, g);
        S("rect", { x: 48, y: py(y) - 11, width: n[y] ? 80 : 0, height: 22, class: sure ? "ss-sure" : "ss-bar" }, g);
        text(g, 18, py(y) + 6, "small", y);
        if (n[y]) text(g, 54, py(y) + 6, "ss-n", `${n[y]} ${n[y] === 1 ? "way" : "ways"}`);
        if (n[y]) press(g, `Height ${y}, ${n[y]} ways. Show one of them.`, () => ((way = y), draw()));
      }
      for (const [x, y] of known) S("circle", { cx: px(x), cy: py(y), r: 9, class: "ss-share" }, svg);
      people.childNodes.forEach((b, i) => b.setAttribute("aria-pressed", open.includes(i + 1)));
      const m = open.length;
      says.textContent = sure ? `${m === k ? "These" : "More than enough,"} ${m} shares fit only one secret. It is ${n.findIndex(Boolean)}.` : `${m === 0 ? "No share is open." : m === 1 ? "One share is open." : "Two shares are open."} Each of the eleven secrets fits in ${n[0] === 1 ? "exactly one way" : `${n[0]} ways`}. Press a height to see ${n[0] === 1 ? "it" : "one of them"}.`;
    };
    const start = () => ((c = range(k).map(() => X.any(11))), (open = []), (way = null), draw());
    box.append(says, people, choice([[2, "Two are needed"], [3, "Three are needed"]], k, (v) => ((k = v), start())), buttons([["Another secret", start]]));
    start();
  },

  plane(box) {
    const spot = [[320, 40], [90, 400], [550, 400], [205, 220], [320, 400], [435, 220], [320, 280]];
    let who = 1, on, seen;
    const svg = picture(box, "0 0 640 440", "Seven cards on the places of a figure with seven lines"), says = line(), said = el('<p class="ss-lines"></p>');
    svg.removeAttribute("role");
    const deal = () => ((on = X.place(X.mix([1, 2, 3, 4, 5, 6, 7]).slice(0, 3))), (seen = []), draw());
    const draw = () => {
      const all = X.triples(on), left = X.without(all, seen), full = seen.length === who;
      svg.replaceChildren();
      X.lines.forEach((l, i) => {
        const cls = `ss-line${left.includes(all[i]) ? (full ? " on" : "") : " off"}`, [a, , b] = l.map((j) => spot[j]);
        if (i === 6) S("circle", { cx: 320, cy: 280, r: 123, class: cls }, svg);
        else S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: cls }, svg);
      });
      spot.forEach(([x, y], i) => {
        const n = on[i], own = seen.includes(n), g = group(svg, { class: `ss-card${own ? " own" : ""}` }), k = left.filter((t) => t.includes(n)).length;
        S("rect", { x: x - 27, y: y - 34, width: 54, height: 68, rx: 6 }, g);
        text(g, x, y + (full && !own && left.length > 1 ? 2 : 10), "ss-card__n", n);
        if (full && !own && left.length > 1) text(g, x, y + 25, "ss-card__k", `${k} of ${left.length}`);
        press(g, `Card ${n}`, () => ((seen = own ? seen.filter((c) => c !== n) : seen.length < who ? [...seen, n] : who === 1 ? [n] : seen), draw()));
      });
      said.innerHTML = [...all].sort((a, b) => a[0] - b[0] || a[1] - b[1]).map((t) => `<span class="${left.includes(t) ? "" : "off"}">${t.join(" ")}</span>`).join("");
      says.textContent = who === 1
        ? full ? `Clara has ${seen[0]}. Four lines avoid it, and each other card lies on two of the four.` : "You are Clara. Which card do you have? Press it."
        : full ? (left.length === 1 ? `Ben has ${list([...seen].sort())}. One line is left, so Anna has ${list(left[0])}.` : `Ben has ${list([...seen].sort())}. That is a whole line, and every line meets it. Then Anna would have no line, so Ben cannot have this hand.`) : `You are Ben. Press your three cards. ${3 - seen.length} to go.`;
    };
    box.append(said, says, choice([[1, "As Clara"], [3, "As Ben"]], who, (v) => ((who = v), (seen = []), draw())), buttons([["Another drawing", deal]]));
    deal();
  },

  rows(box) {
    const kinds = { none: [0, 2, 3].flatMap((r) => [1, 2, 4].map((c) => [r, c])), cards: [[0, 3], [1, 0], [2, 4], [4, 1]] };
    let kind = "none", R, C;
    const svg = picture(box, "0 0 640 470", "The pairs of rows and columns that fit the conversation"), says = line();
    svg.removeAttribute("role");
    const X0 = 170, Y0 = 90, D = 74;
    const draw = () => {
      const fit = kinds[kind], ok = fit.filter(([r, c]) => R[r] === C[c]).length;
      svg.replaceChildren();
      text(svg, 0, Y0 - 34, "small", "Anna's rows");
      text(svg, X0, 14, "small", "Ben's columns");
      for (const r of range(5)) for (const c of range(5)) {
        const here = fit.some(([a, b]) => a === r && b === c), same = R[r] === C[c], g = group(svg, { class: here ? (same ? "ss-pair" : "ss-pair no") : "ss-pair out" });
        S("rect", { x: X0 + c * D, y: Y0 + r * D, width: D - 6, height: D - 6, rx: 4 }, g);
        if (here) text(g, X0 + c * D + 34, Y0 + r * D + 43, "ss-pair__n", same ? R[r] : "≠");
      }
      const head = (x, y, v, used, label, act) => {
        const g = group(svg, { class: `ss-head${used ? "" : " out"}` });
        S("circle", { cx: x, cy: y, r: 27 }, g);
        text(g, x, y + 8, "ss-pair__n", used ? v : "");
        if (used) press(g, `${label}, number ${v}. Change it.`, act);
      };
      for (const i of range(5)) {
        head(X0 - 44, Y0 + i * D + 34, R[i], fit.some(([r]) => r === i), `Row ${i + 1}`, () => ((R[i] = (R[i] + 1) % 4), draw()));
        head(X0 + i * D + 34, Y0 - 36, C[i], fit.some(([, c]) => c === i), `Column ${i + 1}`, () => ((C[i] = (C[i] + 1) % 4), draw()));
      }
      const used = new Set(fit.map(([r]) => R[r])).size;
      says.textContent = ok < fit.length ? `In ${ok} of ${fit.length} fields the two numbers are equal. Press a round button to change a number.` : `All ${fit.length} fields are right, and ${used === 1 ? `everywhere there is the same number. The listener knows it: it is ${R[fit[0][0]]}.` : `${["", "", "two", "three", "four"][used]} different numbers are possible. The listener does not know which one it is.`}`;
    };
    const start = () => ((R = [0, 1, 2, 3, 1]), (C = [2, 0, 3, 1, 0]), draw());
    box.append(says, choice([["none", "Nothing in common"], ["cards", "After the seven cards"]], kind, (v) => ((kind = v), start())));
    start();
  },

  clock(box) {
    let p = 29, a = 9, b = 20;
    const svg = picture(box, "-250 -250 500 500", "The numbers from 1 to p minus 1 on a circle, and the way of the powers of 2"), side = el("<div></div>"), says = line(), ear = el('<p class="quiet"></p>');
    const spot = (m, r = 205) => [r * Math.sin((2 * Math.PI * m) / (p - 1)), -r * Math.cos((2 * Math.PI * m) / (p - 1))];
    const draw = () => {
      const A = X.power(2, a, p), B = X.power(2, b, p), K = X.power(A, b, p);
      svg.replaceChildren();
      S("polyline", { points: range(a + 1).map((i) => spot(X.power(2, i, p)).join()).join(" "), class: "ss-path" }, svg);
      for (let m = 1; m < p; m++) {
        const [x, y] = spot(m), who = m === K ? "key" : m === A ? "anna" : m === B ? "ben" : "";
        S("circle", { cx: x, cy: y, r: who ? 9 : p > 60 ? 2.5 : 4, class: `ss-dot ${who}` }, svg);
        const [u, v] = spot(m, 230);
        if (p < 60 || who) text(svg, u, v + 6, `ss-dot__n ${who}`, m);
      }
      says.innerHTML = inline(`Anna shouts $2^{${a}} = ${A}$, Ben shouts $2^{${b}} = ${B}$. Both can find $2^{${a * b}} = ${K}$, always as remainders on division by ${p}.`);
      ear.textContent = `The line shows the way of the powers of 2 up to Anna's number. A listener who follows it from 1 needs ${a === 1 ? "one step" : `${a} steps`}. Anna needs at most ${2 * Math.floor(Math.log2(a))} multiplications.`;
    };
    const sliders = el("<div></div>");
    const start = () => {
      sliders.replaceChildren(slider("Anna's exponent", 1, p - 2, 1, a, (v) => ((a = v), draw())), slider("Ben's exponent", 1, p - 2, 1, b, (v) => ((b = v), draw())));
      draw();
    };
    side.append(says, sliders, ear, choice([[29, "Prime 29"], [101, "Prime 101"]], p, (v) => ((p = v), ([a, b] = v === 29 ? [9, 20] : [58, 33]), start())));
    box.append(side);
    start();
  },

  grid(box) {
    const N = 33;
    let view = "all", step = 0, mark = 5;
    const says = line(), svg = picture(box, "0 0 640 210", "The messages from 0 to 32 as tiles");
    svg.removeAttribute("role");
    const tiles = range(N).map((m) => {
      const g = group(svg);
      S("rect", { x: 2, y: 2, width: 54, height: 58, rx: 4 }, g);
      text(g, 29, 39, "ss-tile__n", m);
      press(g, `Message ${m}`, () => ((mark = m), draw()));
      return g;
    });
    const where = (m) => (view === "all" ? [m % 11, Math.floor(m / 11)] : [m % 11, m % 3]);
    const now = (m) => [m, X.power(m, 3, N), X.power(X.power(m, 3, N), 7, N)][step];
    const draw = () => {
      tiles.forEach((g, m) => {
        const [x, y] = where(now(m));
        g.style.transform = `translate(${x * 58}px,${y * 70}px)`;
        g.setAttribute("class", `press ss-tile${m === mark ? " on" : ""}${calm() ? " calm" : ""}`);
      });
      go.children[0].disabled = step !== 0;
      go.children[1].disabled = step !== 1;
      go.children[2].disabled = step === 0;
      const tell = [`The message ${mark} in its place.`, `Each message lies on the place of its third power. The message ${mark} is sent as ${now(mark)}.`, `The seventh power brings every tile back. ${X.power(mark, 3, N)} has become ${mark}.`][step];
      const more = view === "all" ? "" : step === 1 ? " No tile has left its row, and whole columns have changed places." : " The row is the remainder on division by 3, the column the remainder on division by 11.";
      says.textContent = tell + more;
    };
    const go = buttons([["Third power", () => ((step = 1), draw())], ["Then the seventh power", () => ((step = 2), draw())], ["Back to the start", () => ((step = 0), draw())]]);
    box.append(says, go, choice([["all", "As everybody sees them"], ["own", "As the owner sees them"]], view, (v) => ((view = v), draw())));
    draw();
  },

  net(box) {
    const at = range(10).map((i) => {
      const r = i < 5 ? 200 : 100, t = (2 * Math.PI * (i % 5)) / 5;
      return [r * Math.sin(t), 18 - r * Math.cos(t)];
    });
    let kind = "true", look, n, caught, seen, alone;
    const svg = picture(box, "-250 -215 500 430", "Ten points with coins on them, joined by fifteen lines"), side = el("<div></div>"), says = line();
    svg.removeAttribute("role");
    const strips = el('<div class="ss-strips"><p>Seen in the conversation</p><div></div><p>Written alone</p><div></div></div>'), [real, film] = strips.querySelectorAll("div");
    const strip = (to, rows) => to.replaceChildren(...rows.slice(-10).map(([l, a, b]) => el(`<span><small>${l + 1}</small><i class="c${a}">${a + 1}</i><i class="c${b}">${b + 1}</i></span>`)));
    const ask = (l) => {
      if (caught) return;
      const c = X.rename(kind === "true" ? X.coloured : X.cheated), [a, b] = X.net[l];
      look = { l, a, b, c };
      n++;
      seen.push([l, c[a], c[b]]);
      caught = c[a] === c[b];
    };
    const draw = () => {
      svg.replaceChildren();
      X.net.forEach(([a, b], l) => {
        const g = group(svg), [p, q] = [at[a], at[b]], end = { x1: p[0], y1: p[1], x2: q[0], y2: q[1] };
        S("line", { ...end, class: `ss-edge${look?.l === l ? " on" : ""}` }, g);
        S("line", { ...end, class: "ss-edge__far" }, g);
        const [mx, my] = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
        S("circle", { cx: mx, cy: my, r: 11, class: "ss-num" }, g);
        text(g, mx, my + 5, "ss-num__n", l + 1);
        press(g, `Line ${l + 1}`, () => (ask(l), draw()));
      });
      at.forEach(([x, y], i) => {
        const open = look && (i === look.a || i === look.b);
        S("circle", { cx: x, cy: y, r: 19, class: open ? `ss-coin c${look.c[i]}` : "ss-coin" }, svg);
        if (open) text(svg, x, y + 6, "ss-coin__n", look.c[i] + 1);
      });
      strip(real, seen);
      strip(film, alone);
      says.textContent = !n ? "Choose a line." : caught ? `Look ${n}: two equal colours. There was no correct colouring, and it took ${n} ${n === 1 ? "look" : "looks"} to find out.` : `Look ${n}: line ${look.l + 1}, two different colours. Somebody whose colouring is wrong at one line would have come so far with the chance ${((14 / 15) ** n * 100).toPrecision(2).replace(/e([+-])0*(\d+)/, (_, s, d) => ` · 10${s === "-" ? "⁻" : ""}${[...d].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]).join("")}`)} %, if the lines are drawn by chance.`;
    };
    const start = () => ((look = null), (n = 0), (caught = false), (seen = []), (alone = []), draw());
    const many = () => {
      for (let i = 0; i < 20 && !caught; i++) ask(X.any(15));
      draw();
    };
    const write = () => {
      for (let i = 0; i < 10; i++) alone.push([X.any(15), ...X.mix([0, 1, 2]).slice(0, 2)]);
      draw();
    };
    side.append(says, buttons([["Twenty looks by chance", many], ["Write ten alone", write], ["Begin again", start]]), choice([["true", "Somebody with a colouring"], ["false", "Somebody without one"]], kind, (v) => ((kind = v), start())), strips);
    box.append(side);
    start();
  },

  shy(box) {
    let say = [true, true], row, state;
    const says = line(), table = el('<div class="ss-table" role="img"></div>');
    const start = () => ((row = X.lay(...say)), (state = "laid"), draw());
    const draw = () => {
      const face = state !== "cut";
      table.replaceChildren(...row.map((c) => el(`<span class="${face ? c : "back"}">${face ? (c === "h" ? "♥\uFE0E" : "♣\uFE0E") : ""}</span>`)));
      table.setAttribute("aria-label", face ? row.map((c) => (c === "h" ? "heart" : "club")).join(", ") : "Five cards, face down");
      go.children[0].disabled = state === "open";
      go.children[1].disabled = state !== "cut";
      const near = X.both(row);
      says.textContent = state === "laid" ? "So the cards are laid. The two see only their own. Then all are turned face down and cut." : state === "cut" ? "Face down, and cut. Nobody knows any more where the row began." : near ? "The two clubs are neighbours in the circle, so both have said yes." : "The two clubs are not neighbours in the circle. Not both have said yes, and nobody can see who.";
    };
    const go = buttons([["Turn down and cut", () => ((row = X.cut(row, X.any(5))), (state = "cut"), draw())], ["Open the cards", () => ((state = "open"), draw())], ["Lay them again", start]]);
    const ask = (i, name) => {
      const r = el(`<div class="ss-ask"><span>${name}</span></div>`);
      r.append(choice([[true, "Yes"], [false, "No"]], true, (v) => ((say[i] = v), start())));
      return r;
    };
    box.append(ask(0, "On the left"), ask(1, "On the right"), table, says, go);
    start();
  },
};
