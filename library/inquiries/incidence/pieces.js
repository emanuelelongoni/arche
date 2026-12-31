// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, inline, S, picture, line, buttons, choice, slider, press, grip } from "../draw.js";
import * as X from "./math.js";

const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const word = (parent, [x, y], text, cls) => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};
const say = (node, words) => (node.innerHTML = inline(words));
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));

export const pieces = {
  coins(box) {
    const K = 60, [W, H] = X.table, says = line();
    let n = 7, pts = X.starts[7].map((p) => [...p]);
    box.append(choice([[7, "Seven coins"], [8, "Eight coins"], [9, "Nine coins"]], 7, (v) => ((n = v), (pts = X.starts[v].map((p) => [...p])), build())), says);
    const svg = picture(box, `-40 -40 ${W * K + 80} ${H * K + 80}`, "Coins on a grid, with a line for each row of three");
    for (let x = 0; x <= W; x++) for (let y = 0; y <= H; y++) dot(svg, [x * K, y * K], 2.5, "coins__spot");
    const under = S("g", {}, svg), over = S("g", {}, svg);
    let grips = [];
    const draw = () => {
      under.replaceChildren();
      const ls = X.linesOf(pts).filter((l) => l.length > 2);
      for (const l of ls) {
        const ends = l.map((i) => pts[i]).sort((a, b) => a[0] - b[0] || a[1] - b[1]), a = ends[0], b = ends.at(-1), d = Math.hypot(b[0] - a[0], b[1] - a[1]), e = [((b[0] - a[0]) / d) * 26, ((b[1] - a[1]) / d) * 26];
        seg(under, [a[0] * K - e[0], a[1] * K - e[1]], [b[0] * K + e[0], b[1] * K + e[1]], l.length === 3 ? "coins__row" : "coins__long");
      }
      grips.forEach((g) => g.draw());
      say(says, X.coinWords(n, ls.filter((l) => l.length === 3).length, ls.filter((l) => l.length > 3).length));
    };
    const build = () => {
      over.replaceChildren();
      grips = pts.map((_, i) =>
        grip(over, {
          label: () => `Coin ${i + 1}, column ${pts[i][0] + 1}, row ${pts[i][1] + 1} from above`,
          cls: "coins__coin",
          step: K,
          at: () => [pts[i][0] * K, pts[i][1] * K],
          to: ([x, y]) => {
            const p = [clamp(Math.round(x / K), 0, W), clamp(Math.round(y / K), 0, H)];
            if (pts.some((r, j) => j !== i && r[0] === p[0] && r[1] === p[1])) return;
            pts[i] = p;
            draw();
          },
        }),
      );
      draw();
    };
    build();
  },

  rule(box) {
    const says = line(), held = el('<div class="rule__names"></div>'), list = el('<div class="rule__rows"></div>');
    let n = 7, rows = [], now = [];
    const back = buttons([["Take the last row back", () => (now.length ? (now = []) : rows.pop(), draw())], ["Begin again", () => ((rows = []), (now = []), draw())]]);
    box.append(choice([[7, "Seven names"], [8, "Eight names"], [9, "Nine names"]], 7, (v) => ((n = v), (rows = []), (now = []), build())), held, says, back, list);
    const draw = (bad) => {
      [...held.children].forEach((b, i) => b.setAttribute("aria-pressed", now.includes(i + 1)));
      list.replaceChildren(...X.range(X.allowed[n]).map((i) => el(`<span class="${rows[i] ? "rule__full" : ""}">${rows[i]?.join(" ") ?? ""}</span>`)));
      say(says, X.ruleWords(n, rows, bad));
    };
    const build = () => {
      held.replaceChildren(
        ...X.range(n).map((i) => {
          const b = el(`<button type="button">${i + 1}</button>`);
          b.addEventListener("click", () => {
            const k = i + 1;
            now = now.includes(k) ? now.filter((x) => x !== k) : [...now, k].sort((a, c) => a - c);
            let bad = null;
            if (now.length === 3) {
              bad = X.clash(rows, now);
              if (!bad) rows.push(now);
              now = [];
            }
            draw(bad);
          });
          return b;
        }),
      );
      draw();
    };
    build();
  },

  world(box) {
    const says = line(), board = el('<div class="world__board"></div>'), list = el('<div class="world__rows"></div>'), hold = el("<div></div>");
    let p = 5, u = 2, lit = null;
    const slide = () => hold.replaceChildren(slider("The remainder $u$", 0, p - 1, 1, u, (v) => ((u = v), draw())));
    box.append(choice(X.primes.map((x) => [x, `$p = ${x}$`]), 5, (v) => ((p = v), (u = Math.min(u, p - 1)), (lit = null), slide(), draw())), hold, says);
    const both = el('<div class="world__both"></div>');
    both.append(board, list);
    box.append(both);
    X.rows8.forEach((r) => {
      const b = el(`<button type="button"></button>`);
      b.addEventListener("click", () => ((lit = lit === r ? null : r), draw()));
      list.append(b);
    });
    const draw = () => {
      const at = X.chart(p, u), K = 440 / p;
      board.replaceChildren();
      const svg = picture(board, "0 0 440 440", at ? "The points of the plane of remainders, with the eight coins" : "The points of the plane of remainders");
      const no = X.fallen(u);
      const on = at && lit && !no ? X.wholeLine(at[X.names8.indexOf(lit[0])], at[X.names8.indexOf(lit[1])], p) : [];
      for (const x of X.range(p)) for (const y of X.range(p)) dot(svg, [(x + 0.5) * K, (p - y - 0.5) * K], K * 0.4, on.some((c) => c[0] === x && c[1] === y) ? "world__on" : "world__spot");
      const where = {};
      at?.forEach((c, i) => (where[c] = [...(where[c] ?? []), X.names8[i]]));
      for (const c in where) {
        const [x, y] = c.split(",").map(Number), z = [(x + 0.5) * K, (p - y - 0.5) * K];
        dot(svg, z, K * 0.33, "world__coin");
        word(svg, [z[0], z[1] + K * 0.13], where[c].join(""), "world__name").setAttribute("style", `font-size:${K * (where[c].length > 1 ? 0.28 : 0.38)}px`);
      }
      if (!at) word(svg, [220, 225], "no sheet of this kind holds all eight", "world__none");
      [...list.children].forEach((b, i) => {
        const r = X.rows8[i], ok = X.holds(p, u, r);
        b.innerHTML = `<b>${[...r].join(" ")}</b> ${no ? "" : ok ? "in a row" : "not in a row"}`;
        b.className = ok || no ? "" : "world__bad";
        b.disabled = no;
        b.setAttribute("aria-pressed", lit === r && !no);
      });
      say(says, X.worldWords(p, u));
    };
    slide();
    draw();
  },

  regions(box) {
    const K = 40, [W, H] = X.sheet, says = line();
    let ls = X.lineStarts.map((l) => l.map((p) => [...p])), field = null;
    const put = (l) => ((field = null), (ls = l.map((r) => r.map((p) => [...p]))), draw());
    box.append(says, buttons([["An endless field", () => ((field = field === null ? 0 : (field + 1) % ls.length), draw())], ["One solution", () => put(X.sixRows)], ["From the beginning", () => put(X.lineStarts)]]));
    const svg = picture(box, `${-(W + 1) * K} ${-(H + 1) * K} ${2 * (W + 1) * K} ${2 * (H + 1) * K}`, "Seven lines, their crossings, and the pieces with three corners");
    const under = S("g", {}, svg), over = S("g", {}, svg), at = ([x, y]) => [x * K, -y * K];
    const draw = () => {
      under.replaceChildren();
      const xs = X.crossings(ls);
      if (xs) for (const t of X.triangles(ls, xs)) S("path", { d: `M${t.map((p) => at(p).map((v) => v.toFixed(1)).join(" ")).join("L")}Z`, class: "regions__three" }, under);
      let words = X.lineWords(ls.length, xs);
      if (xs && xs.length > 1 && field !== null) {
        const s = X.endless(ls)[field], both = [s, s.map((v) => -v)];
        let seen = 0;
        for (const z of both) {
          const c = X.cell(ls, z, W + 1, H + 1);
          if (!X.visible(c, K)) continue;
          seen++;
          S("path", { d: `M${c.map((p) => at(p).map((v) => v.toFixed(1)).join(" ")).join("L")}Z`, class: "regions__field" }, under);
        }
        words = X.fieldWords(...both.map((z) => X.corners(ls, xs, z)), seen);
      }
      for (const [a, b] of ls) {
        const d = Math.hypot(b[0] - a[0], b[1] - a[1]), e = [((b[0] - a[0]) / d) * 60, ((b[1] - a[1]) / d) * 60];
        seg(under, at([a[0] - e[0], a[1] - e[1]]), at([b[0] + e[0], b[1] + e[1]]), "regions__line");
      }
      xs?.forEach((x) => dot(under, at(x.at), x.on.length === 2 ? 7 : 11, `regions__x regions__x--${Math.min(x.on.length, 4)}`));
      grips.forEach((g) => g.draw());
      say(says, words);
    };
    const grips = ls.flatMap((_, i) =>
      [0, 1].map((e) =>
        grip(over, {
          label: () => `Line ${i + 1}, ${e ? "second" : "first"} handle, at ${X.minus(ls[i][e][0])}, ${X.minus(ls[i][e][1])}`,
          cls: "regions__grip",
          step: K / 2,
          at: () => at(ls[i][e]),
          to: ([x, y]) => {
            const p = [clamp(Math.round((2 * x) / K) / 2, -W, W), clamp(Math.round((-2 * y) / K) / 2, -H, H)], o = ls[i][1 - e];
            if (Math.hypot(p[0] - o[0], p[1] - o[1]) < 2) return;
            ls[i][e] = p;
            field = null;
            draw();
          },
        }),
      ),
    );
    draw();
  },

  paint(box) {
    const says = line(), both = el('<div class="paint__both"></div>'), left = el("<div></div>"), list = el('<div class="paint__lines"></div>');
    let n = 7, colour = [...X.paintStart[7]], dots = [];
    box.append(choice([[7, "Seven points"], [13, "Thirteen points"]], 7, (v) => ((n = v), (colour = [...X.paintStart[v]]), build())), says, both);
    both.append(left, list);
    const draw = () => {
      dots.forEach((g, i) => (g.setAttribute("class", `press paint__dot paint__dot--${colour[i]}`), g.setAttribute("aria-label", `Point ${i}, ${colour[i] ? "red" : "blue"}`)));
      const bad = new Set(X.single(n, colour).map(String));
      list.replaceChildren(...X.planeLines(n).map((l) => el(`<span class="${bad.has(String(l)) ? "paint__bad" : ""}">${l.map((i) => `<i class="paint__c${colour[i]}">${i}</i>`).join("")}${bad.has(String(l)) ? "<b>one colour</b>" : ""}</span>`)));
      say(says, X.paintWords(n, colour));
    };
    const build = () => {
      left.replaceChildren();
      const svg = picture(left, "-200 -200 400 400", "The points round a circle");
      dots = X.range(n).map((i) => {
        const a = (i / n) * 2 * Math.PI, g = S("g", { transform: `translate(${(160 * Math.sin(a)).toFixed(1)} ${(-160 * Math.cos(a)).toFixed(1)})` }, svg);
        dot(g, [0, 0], n === 7 ? 34 : 29, "paint__disc");
        word(g, [0, 8], i, "paint__num");
        press(g, `Point ${i}`, () => ((colour[i] = 1 - colour[i]), draw()));
        return g;
      });
      draw();
    };
    build();
  },

  bent(box) {
    const K = 40, says = line();
    let xs = X.bentStart.map((r) => [...r]), bent = false;
    box.append(choice([[false, "Straight lines"], [true, "Broken lines"]], false, (v) => ((bent = v), draw())), says);
    const svg = picture(box, `${-11 * K} ${-10 * K} ${22 * K} ${20 * K}`, "Six coins on two lines, and the three crossings L, M and N"), under = S("g", {}, svg), over = S("g", {}, svg), at = ([x, y]) => [x * K, -y * K];
    const path = (l, cls) => (l.v !== undefined ? seg(under, at([l.v, -12]), at([l.v, 12]), cls) : S("path", { d: `M${[-12, 0, 12].map((x) => at([x, X.height(l, x)]).map((v) => v.toFixed(1)).join(" ")).join("L")}`, class: cls }, under));
    const draw = () => {
      under.replaceChildren();
      const { P, over: six, last } = X.pappus(xs, bent), m = X.miss(xs, bent);
      if (bent) S("rect", { x: 0, y: -10 * K, width: 11 * K, height: 20 * K, class: "bent__water" }, under);
      seg(under, [0, -10 * K], [0, 10 * K], "bent__axis");
      X.longLines.forEach((l) => path(l, "bent__base"));
      six.flat().forEach((l) => path(l, "bent__over"));
      if (m) path(m.ln, "bent__last");
      last.forEach((p, i) => {
        if (!p) return;
        dot(under, at(p), 11, "bent__coin");
        word(under, [at(p)[0] + 24, at(p)[1] - 12], "LMN"[i], "bent__name");
      });
      P.forEach((row, r) => row.forEach((p, i) => word(under, [at(p)[0], at(p)[1] + (r ? -26 : 42)], "ABC"[i] + (r ? "′" : ""), "bent__name")));
      grips.forEach((g) => g.draw());
      say(says, X.bentWords(xs, bent));
    };
    const grips = [0, 1].flatMap((r) =>
      [0, 1, 2].map((i) =>
        grip(over, {
          label: () => `Coin ${"ABC"[i]}${r ? " with a stroke" : ""}, at ${X.minus(xs[r][i])}`,
          cls: "bent__grip",
          step: K / 2,
          at: () => at([xs[r][i], X.height(X.longLines[r], xs[r][i])]),
          to: ([x]) => {
            const v = clamp(Math.round((2 * x) / K) / 2, -10, 10);
            if (xs[r].some((w, j) => j !== i && Math.abs(w - v) < 1)) return;
            xs[r][i] = v;
            draw();
          },
        }),
      ),
    );
    draw();
  },

  own(box) {
    const says = line(), bars = el('<div class="own__bars"></div>');
    let way = "grid", p = 5;
    box.append(choice(X.ways, "grid", (v) => ((way = v), draw())), choice(X.sizes.map((s) => [s, `$${s * s}$ coins`]), 5, (v) => ((p = v), draw())), says, bars);
    const draw = () => {
      bars.replaceChildren(
        ...X.shares(way, p).map(({ k, lines, share }) => {
          const pc = 100 * share;
          return el(`<div class="own__bar"><span>${lines} ${lines === 1 ? "line" : "lines"} with ${k} coins</span><i><b style="width:${Math.max(pc, 0.6)}%"></b></i><em>${pc > 99.95 ? "all pairs" : `${pc.toFixed(1)} % of the pairs`}</em></div>`);
        }),
      );
      say(says, X.ownWords(way, p));
    };
    draw();
  },

  hit(box) {
    const says = line(), both = el('<div class="hit__both"></div>'), K = 80, q = X.q;
    let marks = new Set(), show = null;
    const next = buttons([["Show a line that is not hit", () => ((show = X.unhit(marks)[0] ?? null), draw())], ["Begin again", () => ((marks = new Set()), (show = null), draw())]]);
    box.append(says, next, both);
    const svg = picture(both, `0 0 ${q * K} ${q * K}`, "A board of five by five points");
    const cells = X.range(q * q).map((i) => {
      const x = i % q, y = Math.floor(i / q), g = S("g", { transform: `translate(${x * K} ${(q - 1 - y) * K})` }, svg);
      S("rect", { x: 3, y: 3, width: K - 6, height: K - 6, rx: 8, class: "hit__cell" }, g);
      dot(g, [K / 2, K / 2], 20, "hit__mark");
      press(g, "", () => (marks.has(i) ? marks.delete(i) : marks.add(i), (show = null), draw()));
      return g;
    });
    const draw = () => {
      cells.forEach((g, i) => {
        const x = i % q, y = Math.floor(i / q), on = show?.some((c) => c[0] === x && c[1] === y);
        g.setAttribute("class", `press ${marks.has(i) ? "hit__on" : ""} ${on ? "hit__shown" : ""}`);
        g.setAttribute("aria-label", `Point ${x}, ${y}${marks.has(i) ? ", marked" : ""}${on ? ", on the line that is shown" : ""}`);
      });
      say(says, X.hitWords(marks));
    };
    draw();
  },
};
