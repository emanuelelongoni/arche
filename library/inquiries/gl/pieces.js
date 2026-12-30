// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, inline, S, picture, line, buttons, choice, slider, press, grip, glide } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const say = (node, words) => (node.innerHTML = inline(words));
const head = (parent, [x, y], cls) => {
  const l = Math.hypot(x, y);
  if (l < 1) return;
  const [u, v] = [x / l, y / l], p = (a, b) => `${x - a * u - b * v} ${y - a * v + b * u}`;
  seg(parent, [0, 0], [x - 12 * u, y - 12 * v], `ask__shaft ${cls}`);
  S("path", { d: `M${p(0, 0)}L${p(17, 8)}L${p(17, -8)}Z`, class: `ask__head ${cls}` }, parent);
};
/** The signs of one card, drawn in a small picture. */
const signs = (i) => {
  const [n, c, s] = X.card(i), w = 24;
  const one = (x) => (s === 0 ? `<circle cx="${x}" cy="0" r="9"/>` : s === 1 ? `<rect x="${x - 8}" y="-8" width="16" height="16"/>` : `<path d="M${x} -10L${x + 10} 8L${x - 10} 8Z"/>`);
  return `<svg viewBox="-38 -14 76 28" class="cards__signs cards__signs--${c}" aria-hidden="true">${X.range(n + 1).map((k) => one((k - n / 2) * w)).join("")}</svg>`;
};
const grid = ([[a, b], [c, d]]) => `<span class="pair__m">${[a, b, c, d].map((x) => `<i>${X.minus(x)}</i>`).join("")}</span>`;

export const pieces = {
  stars(box) {
    const K = 190, svg = picture(box, "-215 -215 430 430", "Nine stars and the nine rings where they should stand"), says = line();
    let q = X.lost, held = null, base = null, off = 0, want = 0, two = false, busy = false;
    const at = ([x, y]) => [x * K, -y * K];
    dot(svg, [0, 0], 205, "stars__sky");
    for (const c of X.chart) dot(svg, at(c), 15, "stars__ring");
    const lines = X.links.map(() => S("line", { class: "stars__link" }, svg));
    const stars = X.chart.map((_, i) => {
      const g = S("g", {}, svg);
      dot(g, [0, 0], 26, "stars__far");
      dot(g, [0, 0], 7 + (i % 3), "stars__star");
      press(g, `Star ${i + 1}`, () => fetch(i));
      return g;
    });
    const draw = () => {
      const now = X.chart.map((c) => X.on(q, c));
      lines.forEach((l, k) => {
        const [a, b] = X.links[k].map((i) => at(now[i]));
        Object.entries({ x1: a[0], y1: a[1], x2: b[0], y2: b[1] }).forEach(([n, v]) => l.setAttribute(n, v));
      });
      stars.forEach((g, i) => {
        g.setAttribute("transform", `translate(${at(now[i]).map((v) => v.toFixed(1)).join(" ")})`);
        g.classList.toggle("stars__held", i === held);
        g.classList.toggle("stars__behind", now[i][2] < 0);
      });
      say(says, X.starWords(held, X.home(q), two));
    };
    const round = (deg) => ((q = X.mul(X.turn(X.chart[held], ((deg + off) * Math.PI) / 180), base)), draw());
    const fetch = async (i) => {
      if (busy) return;
      busy = true;
      const from = X.on(q, X.chart[i]), start = q, to = X.chart[i], w = X.wanting(i, q), axis = [from[1] * to[2] - from[2] * to[1], from[2] * to[0] - from[0] * to[2], from[0] * to[1] - from[1] * to[0]], far = Math.acos(Math.min(1, from.reduce((s, x, k) => s + x * to[k], 0)));
      two = false;
      (held = null), (says.textContent = "");
      if (far > 1e-6) await glide(700, (u) => ((q = X.mul(X.turn(axis, u * far), start)), draw(), (says.textContent = "")));
      held = i;
      base = w.m;
      want = Math.round(w.phi / 2) * 2;
      off = w.phi - want;
      bar.disabled = second.disabled = false;
      bar.value = 0;
      base = X.mul(X.turn(X.chart[i], (-off * Math.PI) / 180), base);
      round(0);
      busy = false;
    };
    const turnBar = slider("Turn about it", 0, 360, 2, 0, (v) => ((two = false), held !== null && round(v))), bar = turnBar.querySelector("input");
    const row = buttons([["Bring a second star home too", async () => {
      if (held === null || busy) return;
      busy = true;
      const a = +bar.value, b = want;
      await glide(700, (u) => round(a + u * (b - a)));
      bar.value = b;
      two = true;
      round(b);
      busy = false;
    }], ["Lose the way again", () => {
      if (busy) return;
      (q = X.lost), (held = null), (two = false), (bar.value = 0), (bar.disabled = second.disabled = true);
      draw();
    }]]), second = row.children[0];
    bar.disabled = second.disabled = true;
    box.append(side(says, turnBar, row));
    draw();
  },

  ask(box) {
    const U = 62, V = 31;
    const both = el('<div class="ask__both"></div>');
    box.append(both);
    const left = picture(both, "-175 -165 385 330", "Arrows before the movement"), right = picture(both, "-215 -215 430 430", "Arrows after the movement"), says = line();
    let k = 0, asked = [], spot = [0, 0];
    const g = () => X.hidden[k];
    for (const [svg, u, n] of [[left, U, 2], [right, V, 6]]) for (let i = -n; i <= n; i++) for (const [a, b] of [[[i * u, -n * u], [i * u, n * u]], [[-n * u, i * u], [n * u, i * u]]]) seg(svg, a, b, i ? "ask__grid" : "ask__axis");
    const arrows = [left, right].map((s) => S("g", {}, s));
    const tips = X.range(25).map((i) => [(i % 5) - 2, Math.floor(i / 5) - 2]).filter(([x, y]) => x || y);
    dot(left, [X.wish[0] * U, -X.wish[1] * U], 11, "ask__wish");
    const spots = tips.map((v) => {
      const s = S("g", {}, left);
      dot(s, [v[0] * U, -v[1] * U], 28, "ask__far");
      dot(s, [v[0] * U, -v[1] * U], 5, "ask__tip");
      press(s, `Arrow to ${v.map(X.minus).join(", ")}`, () => {
        if (!asked.some((a) => String(a) === String(v))) asked = [...asked, v];
        draw(X.askWords([...asked.filter((a) => String(a) !== String(v)), v], g()));
      });
      return s;
    });
    const mark = grip(right, { cls: "ask__mark", step: V, label: () => `Your guess: ${spot.map(X.minus).join(", ")}`, at: () => [spot[0] * V, -spot[1] * V], to: ([x, y]) => ((spot = [x / V, -y / V].map((c) => Math.max(-6, Math.min(6, Math.round(c))) + 0)), mark.draw()) });
    const draw = (words) => {
      arrows.forEach((a) => a.replaceChildren());
      // The longest first, so that a shorter one on the same line stays visible.
      [...asked.entries()].sort(([, a], [, b]) => Math.hypot(...b) - Math.hypot(...a)).forEach(([i, v]) => {
        const w = X.on(g(), v), cls = `ask__a${i % 4}`;
        head(arrows[0], [v[0] * U, -v[1] * U], cls);
        head(arrows[1], [w[0] * V, -w[1] * V], cls);
      });
      mark.draw();
      say(says, words);
    };
    const fresh = () => ((asked = []), (spot = [0, 0]), draw(X.askWords([], g())));
    box.append(side(says, buttons([["The hollow point goes here", () => draw(X.guessWords(asked, g(), spot))], ["Another movement", () => ((k = (k + 1) % X.hidden.length), fresh())]])));
    void spots;
    fresh();
  },

  cards(box) {
    const table = el('<div class="cards__table"></div>'), says = line();
    let names = X.renaming(), asked = [];
    const cards = X.range(27).map((i) => {
      const b = el(`<button type="button" class="cards__card">${signs(i)}<span class="cards__name"></span></button>`);
      b.addEventListener("click", () => {
        if (!X.follows(asked).has(i)) asked = [...asked, i];
        draw();
      });
      return b;
    });
    X.range(3).forEach((n) => {
      const block = el('<div class="cards__block"></div>');
      block.append(...cards.slice(9 * n, 9 * n + 9));
      table.append(block);
    });
    const draw = () => {
      const known = X.follows(asked);
      cards.forEach((b, i) => {
        const k = known.has(i);
        b.className = `cards__card ${k ? (asked.includes(i) ? "cards__card--asked" : "cards__card--known") : ""}`;
        b.lastChild.innerHTML = k ? signs(names[i]) : "";
        b.setAttribute("aria-label", `${X.cardName(i)}${k ? `, new name ${X.cardName(names[i])}` : ""}`);
      });
      say(says, X.cardWords(asked, known.size));
    };
    const clear = () => ((asked = []), draw());
    box.append(says, table, buttons([["Forget the names", clear], ["Another renaming", () => ((names = X.renaming()), clear())]]));
    draw();
  },

  chance(box) {
    const svg = picture(box, "-10 -10 580 300", "How many arrows were too many"), says = line();
    let n = 20, list = [];
    const draw = () => {
      svg.replaceChildren();
      const count = X.range(9).map((k) => list.filter((x) => (k === 8 ? x >= 8 : x === k)).length), top = Math.max(1, ...count);
      seg(svg, [0, 240], [560, 240], "chance__line");
      count.forEach((c, k) => {
        const h = (c / top) * 200, x = 8 + k * 62;
        S("rect", { x, y: 240 - h, width: 48, height: h, class: "chance__bar" }, svg);
        S("text", { x: x + 24, y: 272, class: "chance__num" }, svg).textContent = k === 8 ? "8+" : k;
        if (c) S("text", { x: x + 24, y: 232 - h, class: "chance__count" }, svg).textContent = c;
      });
      say(says, X.chanceWords(list, n));
    };
    const go = (k) => ((list = [...list, ...X.range(k).map(() => X.extra(n))]), draw());
    box.append(side(says, buttons([["Once", () => go(1)], ["100 times", () => go(100)]]), el('<p class="quiet">Places in each arrow</p>'), choice([[5, "5"], [20, "20"], [60, "60"], [100, "100"]], n, (v) => ((n = v), (list = []), draw()))));
    draw();
  },

  five(box) {
    const plane = (label) => {
      const d = el(`<div class="five__plane"><p class="quiet">${label}</p></div>`), svg = picture(d, "-6 -6 212 212", label);
      const dots = X.range(16).map((i) => dot(svg, [25 + 50 * (i % 4), 175 - 50 * Math.floor(i / 4)], 18, "five__zero"));
      return { d, dots };
    };
    const a = plane("Before"), b = plane("After"), both = el('<div class="five__both"></div>'), says = line(), points = X.range(16).map((i) => [i % 4, Math.floor(i / 4)]);
    both.append(a.d, b.d);
    let first = [], swapped = false;
    points.forEach((p, i) => a.dots[i].setAttribute("class", `five__l${X.lineOf(p)}`));
    const draw = () => {
      let way = null;
      if (first.length === 3) {
        way = X.lastTwo(first);
        if (swapped) way = [...way.slice(0, 3), way[4], way[3]];
      }
      const from = points.map(() => null);
      if (way) for (const p of points) {
        const [x, y] = X.fiveWays.get(way.join("")).go(p);
        from[4 * y + x] = X.lineOf(p);
      }
      points.forEach((p, i) => {
        const now = first.indexOf(X.lineOf(p));
        b.dots[i].setAttribute("class", way ? `five__l${from[i]}` : now >= 0 && (p[0] || p[1]) ? `five__l${now}` : i ? "five__open" : "five__l-1");
      });
      pick.forEach((n, i) => (n.disabled = first.includes(i) || first.length === 3));
      other.disabled = first.length < 3;
      say(says, X.fiveWords(first, swapped));
    };
    const row = buttons(X.range(5).map((i) => [`Line ${i + 1}`, () => ((first = [...first, i]), draw())])), pick = [...row.children];
    pick.forEach((n, i) => n.prepend(el(`<span class="five__chip five__l${i}"></span>`)));
    const act = buttons([["Exchange the last two", () => ((swapped = !swapped), draw())], ["Begin again", () => ((first = []), (swapped = false), draw())]]), other = act.children[0];
    box.append(both, side(says, row, act));
    draw();
  },

  keyhole(box) {
    const row = el('<div class="keyhole__row"></div>'), says = line();
    let k = 0, n = 2, p = 0, q = 0;
    const draw = () => {
      const seen = X.shown(X.rooms[k], n), mine = X.guessed(seen, p, q);
      row.innerHTML = X.range(7).map((i) => `<span class="keyhole__cell${i >= n ? " keyhole__cell--dark" : ""}"><b>${i < n ? X.minus(seen[i]) : "?"}</b><i class="${i < 2 || i >= n ? "" : mine[i] === seen[i] ? "keyhole__fit" : "keyhole__miss"}">${i < 2 || i >= n ? "" : `${mine[i] === seen[i] ? "✓" : "✗"} ${X.minus(mine[i])}`}</i></span>`).join("");
      say(rule, `Your rule: $a_{k+2} = ${p}\\,a_{k+1} ${q < 0 ? "-" : "+"} ${Math.abs(q)}\\,a_k$`);
      say(says, X.holeWords(seen, p, q));
      look.disabled = n === 7;
    };
    const rule = el('<p class="keyhole__rule"></p>'), bars = [slider("$p$", -3, 3, 1, 0, (v) => ((p = v), draw())), slider("$q$", -3, 3, 1, 0, (v) => ((q = v), draw()))];
    const act = buttons([["Look once more", () => ((n = Math.min(7, n + 1)), draw())], ["Another room", () => {
      (k = (k + 1) % X.rooms.length), (n = 2), (p = q = 0);
      bars.forEach((b) => (b.querySelector("input").value = 0));
      draw();
    }]]), look = act.children[0];
    box.append(row, el('<p class="quiet">Above, the numbers seen. Below, what your rule makes of the two before.</p>'), rule, ...bars, says, act);
    draw();
  },

  slides(box) {
    const u = 11, svg = picture(box, "-235 -235 470 470", "A photograph made of squares"), says = line(), frame = S("rect", { x: -10.5 * u, y: -10.5 * u, width: 21 * u, height: 21 * u, class: "slides__frame" });
    let k = 0, angle = Math.PI / 6, list = X.squares, busy = false;
    const all = X.squares.map(([x, y]) => S("rect", { width: u + 0.4, height: u + 0.4, class: `slides__c${X.paint(x, y)}` }, svg));
    svg.append(frame);
    const put = (places) => all.forEach((r, i) => (r.setAttribute("x", ((places[i][0] - 0.5) * u).toFixed(1)), r.setAttribute("y", ((-places[i][1] - 0.5) * u).toFixed(1))));
    const draw = () => {
      put(list);
      frame.setAttribute("transform", `rotate(${(-angle * 180) / Math.PI})`);
      say(says, X.slideWords(k, angle, list));
      next.textContent = ["Slide the rows", "Slide the columns", "Slide the rows again", "It is turned"][k];
      next.disabled = k === 3;
    };
    const reset = () => ((k = 0), (list = X.squares), draw());
    const row = buttons([["Slide the rows", async () => {
      if (busy || k > 2) return;
      busy = true;
      const from = list, to = X.slid(list, k, angle);
      await glide(650, (t) => put(from.map(([x, y], i) => [x + t * (to[i][0] - x), y + t * (to[i][1] - y)])));
      (list = to), k++, (busy = false);
      draw();
    }], ["Put it back", () => !busy && reset()]]), next = row.children[0];
    const angles = choice([15, 30, 45, 60, 90].map((a) => [a, `$${a}°$`]), 30, (a) => {
      if (busy) return;
      angle = (a * Math.PI) / 180;
      reset();
    });
    box.append(side(says, row, angles));
    draw();
  },

  pair(box) {
    const table = el('<div class="pair__rooms"></div>'), says = line(), word = el('<p class="pair__word" aria-live="polite"></p>');
    let set = X.threeRooms(), w = "", shown = false;
    const show = (words) => {
      const vals = set.list.map((r) => (w ? X.value(w, r) : null));
      if (w && new Set(vals).size > 1) shown = true;
      table.innerHTML = set.list.map((r, i) => `<div class="pair__room"><b>Room ${i + 1}</b><span>${inline("$A$")} ${grid(r[0])}</span><span>${inline("$B$")} ${grid(r[1])}</span><span class="pair__trace">trace <strong>${vals[i] === null ? "" : X.minus(vals[i])}</strong></span></div>`).join("");
      word.innerHTML = `Word: <strong>${w || "none yet"}</strong>`;
      say(says, words ?? X.pairWords(w, vals));
    };
    const add = (c) => ((w = w.length < 8 ? w + c : w), show());
    box.append(table, word, says, buttons([["A", () => add("A")], ["B", () => add("B")], ["Rub out", () => ((w = w.slice(0, -1)), show())]]), el('<p class="quiet">Which room holds another pair?</p>'), buttons([...X.range(3).map((i) => [`Room ${i + 1}`, () => show(X.oddWords(i === set.odd, shown))]), ["Other pairs", () => ((set = X.threeRooms()), (w = ""), (shown = false), show())]]));
    show();
  },
};
