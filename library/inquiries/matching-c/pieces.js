// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group, calm } from "../draw.js";
import * as X from "./math.js";

const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const shuffled = (l) => l.map((x) => [Math.random(), x]).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
const pressed = (node, on) => node.setAttribute("aria-pressed", on);
const wait = (ms) => new Promise((done) => setTimeout(done, calm() ? 0 : ms));

/** The squares of a board with burnt ones; returns the squares that can be pressed. */
function squares(svg, rows, cols, burnt, act) {
  const gone = new Set(burnt.map(String)), all = {};
  for (let r = 0; r < rows; r++)
    for (let c = 0; c < cols; c++) {
      const id = `${r},${c}`, white = (r + c) % 2 === 0;
      const q = S("rect", { x: c, y: r, width: 1, height: 1, class: gone.has(id) ? "sq sq--burnt" : `sq ${white ? "sq--white" : "sq--black"}` }, svg);
      if (gone.has(id)) S("path", { d: `M${c + 0.25} ${r + 0.25}l.5 .5m0 -.5l-.5 .5`, class: "burn" }, svg);
      else {
        all[id] = q;
        if (act) press(q, `${white ? "White" : "Black"} square, row ${r + 1}, column ${c + 1}`, () => act(r, c));
      }
    }
  return all;
}
const domino = (svg, [r, c], [s, d], cls = "domino") => S("rect", { x: Math.min(c, d) + 0.12, y: Math.min(r, s) + 0.12, width: Math.abs(c - d) + 0.76, height: Math.abs(r - s) + 0.76, rx: 0.16, class: cls }, svg);
const beside = ([a, b], [c, d]) => Math.abs(a - c) + Math.abs(b - d) === 1;

export const pieces = {
  board(box) {
    let holes = X.boards.corners, laid = [], first = null, marking = false, marked = [];
    const svg = picture(box, "-.05 -.05 8.1 8.1", "A chessboard with burnt squares");
    svg.removeAttribute("role");
    const says = line();
    let all;
    const over = () => laid.flat().map(String);
    const act = (r, c) => {
      const id = String([r, c]);
      if (marking) {
        if ((r + c) % 2) return;
        marked = marked.some((m) => String(m) === id) ? marked.filter((m) => String(m) !== id) : [...marked, [r, c]];
      } else if (over().includes(id)) (laid = laid.filter((d) => !d.map(String).includes(id))), (first = null);
      else if (first && beside(first, [r, c])) laid.push([first, [r, c]]), (first = null);
      else first = first && String(first) === id ? null : [r, c];
      draw();
    };
    const load = (h) => {
      holes = h;
      laid = [];
      first = null;
      marked = [];
      svg.replaceChildren();
      all = squares(svg, 8, 8, holes, act);
      top = group(svg, { class: "still" });
      draw();
    };
    let top;
    const draw = () => {
      top.replaceChildren();
      if (!marking) for (const [a, b] of laid) domino(top, a, b);
      const near = new Set();
      if (marking) for (const [r, c] of marked) for (const p of [[r - 1, c], [r + 1, c], [r, c - 1], [r, c + 1]]) if (all[p]) near.add(String(p));
      for (const id in all) {
        all[id].classList.toggle("sq--now", String(first) === id && !marking);
        all[id].classList.toggle("sq--in", marking && marked.some((m) => String(m) === id));
        all[id].classList.toggle("sq--near", near.has(id));
      }
      const left = Object.keys(all).length - 2 * laid.length;
      says.textContent = marking
        ? marked.length ? `${many(marked.length, "white square")}, and together ${many(near.size, "black neighbour")}.${near.size < marked.length ? " That is too few." : ""}` : "Press white squares. Their black neighbours light up."
        : left ? `${many(laid.length, "domino", "dominoes")}. ${many(left, "square")} still bare.` : `${laid.length} dominoes, and nothing is bare.`;
    };
    const hand = choice([[false, "Lay dominoes"], [true, "Mark a group"]], false, (v) => ((marking = v), (first = null), draw()));
    box.append(
      caption("Press two neighbours to lay a domino. Press a domino to take it away."),
      choice([["corners", "Two burnt"], ["six", "Six burnt"], ["eight", "Eight burnt"], ["any", "One white, one black"]], "corners", (v) => {
        const pick = (odd) => {
          for (;;) {
            const p = [Math.floor(Math.random() * 8), Math.floor(Math.random() * 8)];
            if ((p[0] + p[1]) % 2 === odd) return p;
          }
        };
        load(X.boards[v] ?? [pick(0), pick(1)]);
      }),
      hand,
      says,
      buttons([["Take all away", () => ((laid = []), (marked = []), (first = null), draw())]]),
    );
    load(holes);
  },

  ask(box) {
    const names = ["Ada", "Ben", "Cem", "Dot", "Eli", "Fay"];
    let crowd, mate, start, asked, by;
    const svg = picture(box, "0 0 620 400", "Six people and six candidates");
    svg.removeAttribute("role");
    const says = line();
    const y = (i) => 40 + 64 * i;
    const holder = (b) => mate.indexOf(b);
    const load = (k) => {
      crowd = X.people[k];
      mate = [...crowd.mate];
      start = mate.indexOf(-1);
      asked = [start];
      by = new Map();
      draw(`${names[start]} has nobody. Press a candidate whom ${names[start]} knows.`);
    };
    const name = (b) => {
      if (start < 0 || by.has(b)) return;
      const who = asked.find((a) => crowd.lists[a].includes(b));
      if (who === undefined) return draw(`Nobody who has been asked knows ${b + 1}.`);
      by.set(b, who);
      const h = holder(b);
      if (h < 0) {
        const old = mate;
        mate = X.shift(mate, { by, free: b }, start);
        const moved = mate.flatMap((c, a) => (c === old[a] ? [] : [names[a]]));
        start = -1;
        asked = [];
        by = new Map();
        return draw(`${b + 1} is free. ${moved.length > 1 ? `${moved.slice(0, -1).join(", ")} and ${moved.at(-1)} move on` : `${moved[0]} moves in`}, and everybody has a candidate.`);
      }
      asked.push(h);
      const open = new Set(asked.flatMap((a) => crowd.lists[a]).filter((c) => !by.has(c)));
      draw(open.size ? `${b + 1} is taken by ${names[h]}. So ask ${names[h]}.` : `${b + 1} is taken by ${names[h]}, and there is nobody left to name. ${asked.length} people have been asked, and together they know ${by.size} candidates.`);
    };
    const draw = (text) => {
      svg.replaceChildren();
      crowd.lists.forEach((l, a) => l.forEach((b) => S("line", { x1: 130, y1: y(a), x2: 490, y2: y(b), class: `tie${mate[a] === b ? " tie--on" : by.get(b) === a ? " tie--ask" : ""}` }, svg)));
      names.forEach((n, a) => {
        const g = group(svg, { class: `who${asked.includes(a) ? " who--asked" : ""}` });
        S("rect", { x: 50, y: y(a) - 22, width: 82, height: 44, rx: 6 }, g);
        S("text", { x: 91, y: y(a) + 7 }, g).textContent = n;
      });
      for (let b = 0; b < 6; b++) {
        const g = group(svg, { class: `who who--b${by.has(b) ? " who--named" : ""}` });
        S("circle", { cx: 512, cy: y(b), r: 24 }, g);
        S("text", { x: 512, y: y(b) + 7 }, g).textContent = b + 1;
        press(g, `Candidate ${b + 1}`, () => name(b));
      }
      says.textContent = text;
    };
    const pick = choice([["one", "One crowd"], ["two", "Another crowd"]], "one", load);
    box.append(caption("Thin lines: who knows whom. Thick lines: who holds whom."), pick, says, buttons([["Begin again", () => load(crowd === X.people.one ? "one" : "two")]]));
    load("one");
  },

  hidden(box) {
    const b = X.board(8, 8, X.boards.eight), { mate } = X.match(b.lists), from = mate.indexOf(-1), holder = (c) => mate.indexOf(c);
    let asked = [from], named = [];
    const svg = picture(box, "-.05 -.05 8.1 8.1", "The board with eight burnt squares, and dominoes on all squares but two");
    const all = squares(svg, 8, 8, X.boards.eight);
    mate.forEach((c, a) => c >= 0 && domino(svg, b.left[a], b.right[c], "domino domino--thin"));
    const says = line();
    const next = () => {
      const a = asked.find((x) => b.lists[x].some((c) => !named.includes(c)));
      if (a === undefined) return false;
      const c = b.lists[a].find((x) => !named.includes(x));
      named.push(c);
      asked.push(holder(c));
      return true;
    };
    const draw = () => {
      for (const id in all) all[id].classList.remove("sq--in", "sq--near");
      asked.forEach((a) => all[b.left[a]].classList.add("sq--in"));
      named.forEach((c) => all[b.right[c]].classList.add("sq--near"));
      const open = asked.some((x) => b.lists[x].some((c) => !named.includes(c)));
      go.children[0].disabled = go.children[1].disabled = !open;
      says.textContent = named.length ? `${many(asked.length, "white square")} asked, ${many(named.length, "black square")} named.${open ? "" : " There is nobody left to ask, and no free square was met. These white squares have no other neighbours."}` : "Twenty-seven dominoes lie. One white square is bare. It asks its neighbours.";
    };
    const go = buttons([
      ["Ask one more", () => (next(), draw())],
      ["Ask to the end", () => {
        while (next());
        draw();
      }],
      ["Begin again", () => ((asked = [from]), (named = []), draw())],
    ]);
    box.append(says, go);
    draw();
  },

  cards(box) {
    const ranks = ["A", "2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K"], suits = ["♠", "♥", "♦", "♣"];
    let piles, hands;
    const table = el('<div class="deal"></div>');
    const says = line();
    const deal = () => {
      const pack = shuffled(ranks.flatMap((_, r) => suits.map((_, s) => [r, s])));
      piles = ranks.map((_, i) => pack.slice(4 * i, 4 * i + 4));
      hands = piles.map((p) => p.map(() => -1));
      table.replaceChildren(
        ...piles.map((p, i) => {
          const pile = el('<div class="pile"></div>');
          p.forEach(([r, s], j) => {
            const card = el(`<button type="button" class="card${s === 1 || s === 2 ? " card--red" : ""}">${ranks[r]}<i>${suits[s]}</i></button>`);
            card.addEventListener("click", () => {
              if (hands.flat().some((h) => h > 0)) hands = piles.map((q) => q.map(() => -1));
              const on = hands[i][j] === 0;
              hands[i] = hands[i].map(() => -1);
              if (!on) hands[i][j] = 0;
              draw();
            });
            pile.append(card);
          });
          return pile;
        }),
      );
      draw();
    };
    const draw = () => {
      [...table.children].forEach((pile, i) => [...pile.children].forEach((card, j) => {
        card.dataset.hand = hands[i][j];
        pressed(card, hands[i][j] >= 0);
      }));
      if (hands.flat().every((h) => h >= 0)) return (says.textContent = "Four hands, each from ace to king, and each with one card of every pile.");
      const got = piles.flatMap((p, i) => p.filter((_, j) => hands[i][j] === 0).map(([r]) => r)), kinds = new Set(got);
      const twice = ranks.filter((_, r) => got.filter((x) => x === r).length > 1), gone = ranks.filter((_, r) => !kinds.has(r));
      says.textContent = !got.length ? "Take one card from each pile." : got.length === 13 && !gone.length ? "Ace to king, one from each pile." : `From ${many(got.length, "pile")}.${twice.length ? ` Twice or more: ${twice.join(", ")}.` : ""} Missing: ${gone.join(", ")}.`;
    };
    const give = (most) => {
      hands = piles.map((p) => p.map(() => -1));
      X.rounds(piles.map((p) => p.map(([r]) => r))).slice(0, most).forEach((mate, h) => mate.forEach((r, i) => (hands[i][piles[i].findIndex(([q], j) => q === r && hands[i][j] < 0)] = h)));
      draw();
    };
    box.append(caption("Thirteen piles of four. Press a card to take it."), table, says, buttons([["Shuffle and deal", deal], ["Show one choice", () => give(1)], ["Show four hands", () => give(4)]]));
    deal();
  },

  rooks(box) {
    let n, burnt, rooks, rows, cols, numbers = null, det = null;
    const svg = picture(box, "0 0 7 7", "A board for rooks");
    svg.removeAttribute("role");
    const says = line(), thrown = line();
    const load = (k) => {
      if (k === "any") {
        n = 6;
        burnt = shuffled(Array.from({ length: 36 }, (_, i) => [Math.floor(i / 6), i % 6])).slice(0, 21);
      } else ({ n, burnt } = X.rookBoards[k]);
      rooks = [];
      rows = new Set();
      cols = new Set();
      numbers = null;
      draw();
    };
    const toggle = (set, i) => (set.has(i) ? set.delete(i) : set.add(i), draw());
    const draw = () => {
      svg.replaceChildren();
      svg.setAttribute("viewBox", `-.9 -.9 ${n + 1} ${n + 1}`);
      const g = X.goodLists(n, burnt);
      const all = squares(svg, n, n, burnt, (r, c) => {
        const i = rooks.findIndex((k) => k[0] === r && k[1] === c);
        if (i >= 0) rooks.splice(i, 1);
        else if (rooks.some((k) => k[0] === r || k[1] === c)) return draw(void (says.textContent = "")), (says.textContent = "A rook stands in this row or column already.");
        else rooks.push([r, c]);
        draw();
      });
      for (const id in all) all[id].classList.remove("sq--black"), all[id].classList.add("sq--white");
      for (let i = 0; i < n; i++) {
        for (const [set, word, x, y] of [[rows, "Row", -0.45, i + 0.5], [cols, "Column", i + 0.5, -0.45]]) {
          if (set.has(i)) S("rect", word === "Row" ? { x: 0, y: i + 0.06, width: n, height: 0.88, class: "strip" } : { x: i + 0.06, y: 0, width: 0.88, height: n, class: "strip" }, svg);
          const k = S("circle", { cx: x, cy: y, r: 0.27, class: `head${set.has(i) ? " head--on" : ""}` }, svg);
          press(k, `${word} ${i + 1}`, () => toggle(set, i));
        }
      }
      if (numbers) numbers.forEach((r, i) => r.forEach((x, j) => g[i].includes(j) && (S("text", { x: j + 0.5, y: i + 0.62, class: "entry" }, svg).textContent = x)));
      for (const [r, c] of rooks) S("path", { d: `M${c + 0.22} ${r + 0.8}h.56v-.12h-.08v-.26h.08v-.24h-.12v.08h-.1v-.08h-.12v.08h-.1v-.08h-.12v.24h.08v.26h-.08z`, class: "rook" }, svg);
      const bare = g.some((l, r) => l.some((c) => !rows.has(r) && !cols.has(c))), k = rooks.length, l = rows.size + cols.size;
      const can = g.some((m, r) => m.some((c) => !rooks.some((q) => q[0] === r || q[1] === c)));
      says.textContent = `${many(k, "rook")}${can ? "" : ", and no other can be added"}. ${l ? `${many(l, "line")}, ${bare ? "and some good squares lie on none" : "and all good squares lie on them"}. ` : ""}${l && !bare ? (k === l ? "So nobody can place more." : `So nobody can place more than ${l}.`) : ""}`;
      thrown.textContent = numbers ? `Determinant modulo 101: ${det}. ${det ? `So ${n} rooks can stand.` : `This decides nothing. If ${n} rooks can stand, 0 comes with a chance of at most ${n} in 101. Throw again.`}` : "";
    };
    box.append(
      el("<div class='side'></div>"),
    );
    const side = box.lastElementChild;
    side.append(
      caption("Press a square to put a rook there. Press a round knob to draw a line through its row or column."),
      choice([["two", "Two by two"], ["block", "A burnt block"], ["repaired", "One repaired"], ["any", "By chance"]], "two", load),
      says,
      buttons([
        ["Throw numbers", () => {
          const good = X.goodLists(n, burnt);
          numbers = good.map((l) => Array.from({ length: n }, (_, c) => (l.includes(c) ? Math.floor(Math.random() * 101) : 0)));
          det = X.det(numbers, 101);
          draw();
        }],
        ["Show the best", () => {
          const g = X.goodLists(n, burnt), m = X.match(g), l = X.lines(g, m.mate);
          rooks = m.mate.flatMap((c, r) => (c < 0 ? [] : [[r, c]]));
          rows = new Set(l.rows);
          cols = new Set(l.cols);
          numbers = null;
          draw();
        }],
        ["Clear", () => ((rooks = []), rows.clear(), cols.clear(), (numbers = null), draw())],
      ]),
      thrown,
    );
    load("two");
  },

  coin(box) {
    const kinds = { six: [2, 3, []], nine: [3, 3, []], big: [6, 6, []], cut: [6, 6, [[0, 0], [5, 5]]] };
    let rows, cols, burnt, next, way, over, plan = false, turn = 0;
    const svg = picture(box, "0 0 6 6", "A board for the coin");
    svg.removeAttribute("role");
    const says = line();
    const at = (v) => [Math.floor(v / cols), v % cols];
    const load = (k) => {
      [rows, cols, burnt] = kinds[k];
      next = X.boardGraph(rows, cols, burnt);
      svg.setAttribute("viewBox", `-.05 -.05 ${Math.max(cols, 3) + 0.1} ${rows + 0.1}`);
      again();
    };
    const again = () => {
      turn++;
      way = [];
      over = false;
      draw("Put the coin on a square.");
    };
    const go = async (r, c) => {
      const v = r * cols + c;
      if (over || way.length % 2 === 1) return;
      if (way.length && (!next[way.at(-1)].includes(v) || way.includes(v))) return draw("The coin goes to a neighbouring square on which it has not been.");
      way.push(v);
      const mine = ++turn;
      if (!next[v].some((w) => !way.includes(w))) {
        over = true;
        return draw("I cannot move. You have won.");
      }
      draw("I am thinking.");
      await wait(450);
      if (mine !== turn) return;
      way.push(X.coinMove(next, new Set(way), v));
      over = !next[way.at(-1)].some((w) => !way.includes(w));
      draw(over ? "You cannot move. I have won." : "Your move.");
    };
    const draw = (text) => {
      svg.replaceChildren();
      const all = squares(svg, rows, cols, burnt, go);
      if (plan) {
        const sides = next.map((l, v) => ((at(v)[0] + at(v)[1]) % 2 ? [] : l));
        X.match(sides).mate.forEach((w, v) => w >= 0 && domino(svg, at(v), at(w), "domino domino--thin"));
      }
      way.forEach((v) => all[at(v)].classList.add("sq--been"));
      way.slice(1).forEach((v, i) => {
        const [a, b] = at(way[i]), [c, d] = at(v);
        S("line", { x1: b + 0.5, y1: a + 0.5, x2: d + 0.5, y2: c + 0.5, class: `step${i % 2 ? "" : " step--mine"}` }, svg);
      });
      if (way.length) {
        const [r, c] = at(way.at(-1));
        S("circle", { cx: c + 0.5, cy: r + 0.5, r: 0.27, class: "coin" }, svg);
      }
      says.textContent = text;
    };
    const show = buttons([["Dominoes", () => ((plan = !plan), pressed(show.firstChild, plan), draw(says.textContent))], ["Begin again", again]]);
    pressed(show.firstChild, false);
    box.append(el("<div class='side'></div>"));
    box.lastElementChild.append(choice([["six", "Two by three"], ["nine", "Three by three"], ["big", "Six by six"], ["cut", "Without two corners"]], "six", load), says, caption("Black steps are mine, coloured steps are yours."), show);
    load("six");
  },

  overlay(box) {
    const at = [[70, 60], [190, 45], [320, 70], [450, 50], [560, 85], [60, 180], [180, 170], [300, 190], [430, 170], [555, 200], [130, 280], [255, 290], [385, 285], [500, 295]];
    let one, two, goal;
    const svg = picture(box, "0 0 620 340", "Two matchings of the same points");
    svg.removeAttribute("role");
    const says = line();
    const size = (m) => m.filter((v) => v >= 0).length / 2;
    const load = () => {
      [one, two] = X.twoAnswers(at, 165);
      goal = size(two);
      draw("");
    };
    const draw = (text) => {
      svg.replaceChildren();
      for (const p of X.overlay(one, two)) {
        const g = group(svg);
        for (const [m, cls] of [[one, "black"], [two, "red"]]) for (const v of p.points) if (m[v] > v) {
          const [x1, y1] = at[v], [x2, y2] = at[m[v]], off = p.same ? (cls === "black" ? -4 : 4) : 0, l = Math.hypot(x2 - x1, y2 - y1), dx = (-(y2 - y1) / l) * off, dy = ((x2 - x1) / l) * off;
          S("line", { x1: x1 + dx, y1: y1 + dy, x2: x2 + dx, y2: y2 + dy, class: `lay lay--${cls}` }, g);
          S("line", { x1, y1, x2, y2, class: "lay lay--wide" }, g);
        }
        for (const v of p.points) S("circle", { cx: at[v][0], cy: at[v][1], r: 9, class: "point" }, g);
        if (p.points.length === 1) continue;
        press(g, p.same ? "A common line" : `A ${p.closed ? "loop" : "path"} with ${p.points.length} points`, () => {
          const before = size(one);
          [one, two] = X.exchange(one, two, p.points);
          const won = size(one) - before;
          draw(p.same ? "A line that both have. Nothing changes." : `${p.closed ? "A loop" : "A path"}, exchanged. ${won > 0 ? "Black has one more line." : won < 0 ? "Black has one line less." : "Black has as many lines as before."}`);
        });
      }
      const a = size(one), b = size(two);
      says.textContent = `${text ? `${text} ` : ""}Black ${a}, red ${b}. ${a > goal ? `Black has more than the ${goal} that red had at the beginning.` : a === goal ? `Black has as many lines as red had at the beginning, ${goal}.` : `Red had ${goal} at the beginning.`}`;
    };
    box.append(caption("Press a connected piece to exchange the two colours on it. Bring black to the number of lines that red has at the beginning. A line in both colours side by side is one line that both have."), says, buttons([["Two others", load]]));
    load();
  },

  crowd(box) {
    const ring = (n, cx, cy, r, turn = -90) => Array.from({ length: n }, (_, i) => [cx + r * Math.cos(((360 / n) * i + turn) * (Math.PI / 180)), cy + r * Math.sin(((360 / n) * i + turn) * (Math.PI / 180))]);
    const three = [-90, 30, 150].flatMap((t) => {
      // a stands inside, then d and e, then b and c outside
      const p = (r, w) => [300 + r * Math.cos(((t + w) * Math.PI) / 180), 285 + r * Math.sin(((t + w) * Math.PI) / 180)];
      return [p(80, 0), p(235, -17), p(235, 17), p(155, -24), p(155, 24)];
    });
    const kinds = {
      sixteen: { next: X.sixteen, at: [[300, 285], ...three] },
      tables: { next: [[1, 2], [0, 2], [0, 1], [4, 5], [3, 5], [3, 4]], at: [...ring(3, 165, 250, 95), ...ring(3, 435, 250, 95)] },
      cube: { next: [[1, 3, 4], [0, 2, 5], [1, 3, 6], [0, 2, 7], [0, 5, 7], [1, 4, 6], [2, 5, 7], [3, 4, 6]], at: [...ring(4, 300, 265, 215, -45), ...ring(4, 300, 265, 95, -45)] },
    };
    let who, pairs, gone, first, home = false;
    const svg = picture(box, "0 0 600 530", "A crowd");
    svg.removeAttribute("role");
    const says = line();
    const load = (k) => {
      who = kinds[k];
      pairs = [];
      gone = [];
      first = -1;
      draw();
    };
    const act = (v) => {
      let word = "";
      const mine = pairs.find((p) => p.includes(v));
      if (home) {
        gone = gone.includes(v) ? gone.filter((w) => w !== v) : [...gone, v];
        pairs = pairs.filter((p) => !p.includes(v));
      } else if (gone.includes(v)) word = "This person has gone home. ";
      else if (mine) pairs = pairs.filter((p) => p !== mine);
      else if (first < 0 || first === v) first = first === v ? -1 : v;
      else if (who.next[v].includes(first)) pairs.push([first, v]), (first = -1);
      else (word = "These two do not know each other. "), (first = v);
      draw(word);
    };
    const draw = (word = "") => {
      svg.replaceChildren();
      const pieces = X.parts(who.next, gone), odd = pieces.filter((p) => p.length % 2), inOdd = gone.length ? odd.flat() : [];
      who.next.forEach((l, a) => l.forEach((b) => b > a && S("line", { x1: who.at[a][0], y1: who.at[a][1], x2: who.at[b][0], y2: who.at[b][1], class: `tie${pairs.some((p) => p.includes(a) && p.includes(b)) ? " tie--on" : gone.includes(a) || gone.includes(b) ? " tie--gone" : ""}` }, svg)));
      who.at.forEach(([x, y], v) => {
        const c = S("circle", { cx: x, cy: y, r: 19, class: `man${gone.includes(v) ? " man--gone" : pairs.some((p) => p.includes(v)) ? " man--paired" : v === first ? " man--now" : inOdd.includes(v) ? " man--odd" : ""}` }, svg);
        press(c, `Person ${v + 1}`, () => act(v));
      });
      const alone = who.at.length - gone.length - 2 * pairs.length;
      says.textContent = word + (gone.length ? `${many(gone.length, "person", "people")} at home, and ${many(odd.length, "odd piece")}${pieces.length > odd.length ? `, ${many(pieces.length - odd.length, "even piece")}` : ""}.${odd.length > gone.length ? " Too many odd pieces: not all can be paired." : ""}` : alone ? `${many(pairs.length, "pair")}. ${many(alone, "person", "people")} alone.` : `${pairs.length} pairs, and nobody is alone.`);
    };
    box.append(el("<div class='side'></div>"));
    box.lastElementChild.append(
      choice([["sixteen", "Sixteen people"], ["tables", "Two tables"], ["cube", "Eight people"]], "sixteen", load),
      choice([[false, "Make pairs"], [true, "Send somebody home"]], false, (v) => ((home = v), (first = -1), draw())),
      caption("Lines join people who know each other. Press two of them to make a pair, and one of a pair to part them."),
      says,
      buttons([["Begin again", () => ((pairs = []), (gone = []), (first = -1), draw())]]),
    );
    load("sixteen");
  },

  solid(box) {
    const { faces, flat, next } = X.ico;
    let pairs = [], first = -1;
    const svg = picture(box, "-3.7 -4.05 7.4 6.35", "The twenty triangles of an icosahedron, pressed flat");
    svg.removeAttribute("role");
    const says = line();
    const names = faces.map((_, i) => (i === 19 ? "The back" : `Triangle ${i + 1}`));
    const tint = (k) => `color-mix(in srgb, var(--you) ${[88, 30, 62, 16, 75, 45, 95, 22, 54, 37][k]}%, #fff)`;
    const act = (i) => {
      const mine = pairs.findIndex((p) => p?.includes(i));
      let word = "";
      if (mine >= 0) pairs[mine] = null;
      else if (first < 0 || first === i) first = first === i ? -1 : i;
      else if (next[i].includes(first)) {
        const k = Array.from({ length: 10 }, (_, j) => j).find((j) => !pairs[j]);
        pairs[k] = [first, i];
        first = -1;
      } else (word = "These two have no common side. "), (first = i);
      draw(word);
    };
    const draw = (word = "") => {
      svg.replaceChildren();
      // the back first, as the ground on which the others lie
      for (const i of [19, ...faces.keys()].slice(0, 20)) {
        const k = pairs.findIndex((p) => p?.includes(i));
        const shape = i === 19 ? S("rect", { x: -3.62, y: -3.97, width: 7.24, height: 6.19, rx: 0.3 }, svg) : S("polygon", { points: faces[i].map((v) => flat[v].join()).join(" ") }, svg);
        shape.setAttribute("class", `face${i === first ? " face--now" : ""}`);
        if (k >= 0) shape.style.fill = tint(k);
        press(shape, names[i], () => act(i));
      }
      for (const [k, p] of pairs.entries()) {
        if (!p) continue;
        // no line between the two of a pair
        const [a, b] = faces[p[0]].filter((v) => faces[p[1]].includes(v)).map((v) => flat[v]);
        const s = S("line", { x1: a[0] + (b[0] - a[0]) * 0.04, y1: a[1] + (b[1] - a[1]) * 0.04, x2: b[0] + (a[0] - b[0]) * 0.04, y2: b[1] + (a[1] - b[1]) * 0.04, class: "seam" }, svg);
        s.style.stroke = tint(k);
      }
      const n = pairs.filter(Boolean).length;
      says.textContent = word + (n === 10 ? "Ten pairs. The whole solid is covered." : `${many(n, "pair")}. ${20 - 2 * n} triangles alone.`);
    };
    box.append(el("<div class='side'></div>"));
    box.lastElementChild.append(
      caption("The solid is pressed flat. The large field round the others is the twentieth triangle, at the back. Press two neighbours to join them, and a pair to part it."),
      says,
      buttons([
        ["Finish it", () => {
          const done = X.crowdMatch(next, pairs.filter(Boolean).flat());
          const all = [...pairs.filter(Boolean), ...done];
          pairs = all.length === 10 ? all : [...X.crowdMatch(next)];
          first = -1;
          draw(all.length === 10 ? "" : "Your pairs left some triangle alone, so here is another way. ");
        }],
        ["Begin again", () => ((pairs = []), (first = -1), draw())],
      ]),
    );
    draw();
  },
};
