// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, group, inline } from "../draw.js";
import * as X from "./math.js";

const word = (g, x, y, t, cls = "") => { const n = S("text", { x, y, class: cls }, g); n.textContent = t; return n; };
const per = (x) => `${Math.round(100 * x)}\\,\\%`;

export const pieces = {
  coins(box) {
    const w = [4, 1, 1, 2], names = ["both heads", "first heads, second tails", "first tails, second heads", "both tails"];
    const svg = picture(box, "0 0 640 440", "The four cases for two coins, as squares"), says = line();
    word(svg, 300, 34, "second heads"), word(svg, 490, 34, "second tails"), word(svg, 100, 145, "first heads"), word(svg, 100, 335, "first tails");
    const layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      const all = w.reduce((a, b) => a + b, 0);
      w.forEach((n, i) => {
        const x = 300 + 190 * (i % 2), y = 140 + 190 * (i >> 1), h = 28 * Math.sqrt(n);
        S("rect", { x: x - 92, y: y - 92, width: 184, height: 184, class: "te-field" }, layer);
        S("rect", { x: x - h, y: y - h, width: 2 * h, height: 2 * h, class: "te-weight" }, layer);
        word(layer, x, y + 9, n, n ? "te-white te-big" : "te-big");
      });
      const row = (a, b) => (a + b ? `$${per(a / (a + b))}$` : "nothing, for this never happens");
      says.innerHTML = all ? inline(`The second coin shows heads with the chance $${per((w[0] + w[2]) / all)}$. If the first shows heads, it is ${row(w[0], w[1])}. If the first shows tails, it is ${row(w[2], w[3])}.`) : "Nothing can happen at all.";
    };
    box.append(says, ...w.map((n, i) => slider(names[i][0].toUpperCase() + names[i].slice(1), 0, 10, 1, n, (v) => ((w[i] = v), draw()))));
    draw();
  },

  tests(box) {
    let s = 0.95, t = 0.05;
    const svg = picture(box, "0 0 640 400", "Two groups, their chances in three tests, and two numbers to compare"), says = line(), layer = group(svg);
    ["test 1", "test 2", "test 3"].forEach((n, k) => word(svg, 215 + 90 * k, 34, n));
    const want = [X.passed(X.groups, [1, 2]), X.passed(X.groups, [0, 1, 2])];
    const draw = () => {
      layer.replaceChildren();
      const g = s > t ? X.explain(s, t) : null, ok = g && g.every(({ n, t }) => n > -1e-9 && t.every((x) => x > -1e-9 && x < 1 + 1e-9));
      [0, 1].forEach((i) => {
        const y = 52 + 170 * i;
        word(layer, 84, y + 70, `group ${i + 1}`), word(layer, 84, y + 98, ok ? `${Math.round(g[i].n)} people` : "");
        [0, 1, 2].forEach((k) => {
          const x = 190 + 90 * k, p = k ? (ok ? g[i].t[k] : 0) : [s, t][i];
          S("rect", { x, y, width: 50, height: 140, class: "te-frame" }, layer), S("rect", { x, y: y + 140 * (1 - p), width: 50, height: 140 * p, class: "te-fill" }, layer), (ok || !k) && word(layer, x + 25, y + 164, `${Math.round(100 * p)} %`);
        });
      });
      const got = ok ? [X.passed(g, [1, 2]), X.passed(g, [0, 1, 2])] : null;
      ["2 and 3", "all three"].forEach((name, k) => {
        const y = 110 + 170 * k, hit = got && Math.abs(got[k] - want[k]) < 0.6;
        word(layer, 545, y - 42, name), word(layer, 545, y + 2, got ? Math.round(got[k]) : "–", `te-huge ${hit ? "te-hit" : ""}`), word(layer, 545, y + 34, `counted ${Math.round(want[k])}`);
      });
      says.innerHTML = inline(!ok ? "No such groups: a chance would be below $0$ or above $1$." : got.every((x, k) => Math.abs(x - want[k]) < 0.6) ? "**Everything fits.**" : "The tables of test 1 with test 2 and of test 1 with test 3 are right. The two numbers on the right are not yet both right.");
    };
    box.append(says, slider("Group 1 in test 1", 0.7, 1, 0.05, s, (v) => ((s = v), draw())), slider("Group 2 in test 1", 0, 0.4, 0.05, t, (v) => ((t = v), draw())));
    draw();
  },

  loops(box) {
    let rows = [0, 2];
    const svg = picture(box, "0 0 640 520", "Four strings that cross and are closed to loops"), says = line(), layer = group(svg);
    const x = (i) => 60 + 70 * i, top = 130, step = 52;
    const draw = () => {
      layer.replaceChildren();
      const now = [0, 1, 2, 3], way = [0, 1, 2, 3].map((i) => `M${x(i)} ${top}`);
      for (let r = 0; r < 5; r++) {
        const k = rows[r];
        if (k !== undefined) [now[k], now[k + 1]] = [now[k + 1], now[k]];
        now.forEach((s, i) => { const y = top + step * (r + 1); way[s] += `C${x(k === undefined ? i : i === k ? k + 1 : i === k + 1 ? k : i)} ${y - step / 2} ${x(i)} ${y - step / 2} ${x(i)} ${y}`; });
      }
      const p = []; now.forEach((s, i) => (p[s] = i));
      const { at, n } = X.loops(p), low = top + 5 * step;
      way.forEach((d, s) => S("path", { d, class: `te-string te-c${at[s]}` }, layer));
      for (let i = 0; i < 4; i++) { const r = 340 + 70 * (3 - i), h = 26 + 26 * (3 - i); S("path", { d: `M${x(i)} ${low}C${x(i)} ${low + h * 1.3} ${r} ${low + h * 1.3} ${r} ${low}V${top}C${r} ${top - h * 1.3} ${x(i)} ${top - h * 1.3} ${x(i)} ${top}`, class: `te-string te-c${at[i]}` }, layer); }
      says.innerHTML = inline(`**${n} ${n === 1 ? "loop" : "loops"}**, and the trace is $${n === 1 ? "n" : `n^${n}`}$.`);
    };
    const cross = (k) => ((rows = rows.length === 5 ? [k] : [...rows, k]), draw());
    box.append(says, buttons([["Cross 1 and 2", () => cross(0)], ["Cross 2 and 3", () => cross(1)], ["Cross 3 and 4", () => cross(2)], ["Begin again", () => ((rows = []), draw())]]));
    draw();
  },

  net(box) {
    let name = "prism", col = [];
    const svg = picture(box, "0 0 600 520", "A net with three lines at each corner"), says = line(), layer = group(svg);
    svg.removeAttribute("role");
    const show = () => {
      layer.replaceChildren();
      const net = X.nets[name], O = X.around(net);
      col = net.lines.map(() => 0);
      const ways = net.lines.map(([a, b], k) => { const d = `M${net.at[a]}L${net.at[b]}`, g = group(layer), long = name === "houses" && k > 5; S("path", { d, class: "te-far" }, g); const p = S("path", { d }, g), f = long ? 0.3 : 0.5, [x, y] = [0, 1].map((i) => net.at[a][i] * (1 - f) + net.at[b][i] * f), c = S("circle", { cx: x, cy: y, r: 17, class: "te-disc" }, g), t = word(g, x, y + 7, ""); press(g, `Line ${k + 1}`, () => ((col[k] = (col[k] + 1) % 4), draw())); return { g, p, c, t }; });
      const dots = net.at.map(([cx, cy]) => { const g = group(layer); S("circle", { cx, cy, r: 19, class: "te-corner" }, g); return [g, word(g, cx, cy + 10, "", "te-white te-big")]; });
      const draw = () => {
        ways.forEach(({ p, t }, k) => (p.setAttribute("class", `te-line te-l${col[k]}`), (t.textContent = col[k] || "")));
        const signs = O.map((o) => X.sign(o.map((k) => col[k])));
        signs.forEach((s, i) => (dots[i][1].textContent = s > 0 ? "+" : s < 0 ? "−" : ""));
        const plus = signs.filter((s) => s > 0).length, minus = signs.filter((s) => s < 0).length, left = signs.length - plus - minus;
        says.innerHTML = inline(left ? `${left} ${left === 1 ? "corner is" : "corners are"} not finished.` : `All corners are finished: $${plus}$ plus and $${minus}$ minus.`);
      };
      draw();
    };
    box.append(says, choice([["prism", "Prism"], ["tetra", "Tetrahedron"], ["cube", "Cube"], ["houses", "Hexagon"]], name, (v) => ((name = v), show())), buttons([["Wipe the colours", show]]));
    show();
  },

  pascal(box) {
    let p = 2, rows = 5;
    const svg = picture(box, "0 0 560 500", "Pascal's triangle with marked fields"), says = line(), layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      const a = Math.min(60, 540 / rows), h = Math.min(54, 490 / rows);
      let n = 0;
      X.pascal(rows, p).forEach((row, r) => row.forEach((v, c) => { if (v) n++; S("rect", { x: 280 + a * (c - r / 2 - 0.5), y: 5 + h * r, width: a * 0.92, height: h * 0.92, class: v ? "te-on" : "te-none" }, layer); }));
      says.innerHTML = inline(`With $${rows}$ ${rows === 1 ? "row" : "rows"} there are $${n}$ marked fields among $${(rows * (rows + 1)) / 2}$.`);
    };
    box.append(says, choice([[2, "Odd numbers"], [3, "Not divisible by 3"]], p, (v) => ((p = v), draw())), slider("Rows", 1, 32, 1, rows, (v) => ((rows = v), draw())));
    draw();
  },

  letters(box) {
    let n = 5, words = [];
    const svg = picture(box, "0 0 560 560", "A board of words with two letters"), says = line(), layer = group(svg);
    svg.removeAttribute("role");
    const show = () => {
      layer.replaceChildren(), (words = []);
      const a = 480 / n, fields = [];
      for (let k = 0; k < n; k++) word(layer, 70 + a * (k + 0.5), 46, k, "te-big"), word(layer, 40, 70 + a * (k + 0.5) + 10, k, "te-big");
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const g = group(layer); fields.push({ w: [i, j], r: S("rect", { x: 72 + a * j, y: 72 + a * i, width: a - 4, height: a - 4, rx: 6 }, g), t: word(g, 70 + a * (j + 0.5), 70 + a * (i + 0.5) + 8, `${i}${j}`) }); press(g, `Word ${i}${j}`, () => { const k = words.findIndex((w) => w[0] === i && w[1] === j); k < 0 ? words.push([i, j]) : words.splice(k, 1); draw(); }); }
      const draw = () => {
        let bad = 0;
        for (const { w, r, t } of fields) {
          const on = words.some((v) => v[0] === w[0] && v[1] === w[1]), hit = words.some((v) => (v[0] !== w[0] || v[1] !== w[1]) && X.near(n, v, w));
          bad += on && hit, r.setAttribute("class", on ? (hit ? "te-bad" : "te-on") : hit ? "te-shade" : "te-free"), t.setAttribute("class", on ? "te-white" : "");
        }
        says.innerHTML = inline(`${words.length} ${words.length === 1 ? "word" : "words"}. ${bad ? "Some of them could be mistaken for each other." : words.length > 1 ? "All are safe from each other." : ""}`);
      };
      draw();
    };
    box.append(says, choice([[5, "Five letters"], [7, "Seven letters"]], n, (v) => ((n = v), show())), buttons([["Empty the board", show]]));
    show();
  },

  umbrella(box) {
    let a = 25;
    const svg = picture(box, "0 0 560 450", "An umbrella with five ribs"), says = line(), layer = group(svg);
    const at = ([x, y, z]) => [280 + 250 * x + 20 * y, 60 + 290 * z + 85 * y];
    const draw = () => {
      layer.replaceChildren();
      const r = [0, 1, 2, 3, 4].map((k) => X.rib(a, k)), P = r.map(at);
      S("path", { d: `M${P.join("L")}Z`, class: "te-cloth" }, layer);
      S("path", { d: `M${at([0, 0, 0])}L${at([0, 0, 1])}`, class: "te-handle" }, layer);
      r.forEach((u, k) => S("path", { d: `M${at([0, 0, 0])}L${P[k]}`, class: k === 1 || k === 3 ? "te-rib te-two" : "te-rib" }, layer));
      P.forEach(([x, y], k) => { const back = r[k][1] < -0.02; word(layer, x + (x < 280 ? -1 : 1) * (back ? 26 : 16), y + (back ? -6 : 30), k, "te-big"); });
      const g = (u, v) => ((Math.acos(Math.max(-1, Math.min(1, X.dot(u, v)))) * 180) / Math.PI).toFixed(1);
      says.innerHTML = inline(`Neighbours form the angle $${g(r[0], r[1])}°$. Ribs $1$ and $3$, like all that are two apart, form the angle $${g(r[1], r[3])}°$. Between a rib and the handle it is $${a.toFixed(1)}°$.`);
    };
    box.append(says, slider("Open it", 5, 85, 0.5, a, (v) => ((a = v), draw())));
    draw();
  },
};
