// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const any = (n) => Math.floor(Math.random() * n);
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const label = (to, x, y, text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const used = (box, view, text) => {
  const svg = picture(box, view, text);
  svg.setAttribute("role", "group");
  return svg;
};
const spaced = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, "\\,");

export const pieces = {
  check(box) {
    const RIGHT = [2, 9, 8, 0, 2, 0, 2], says = line(), row = el('<div class="digits"></div>');
    let now = [...RIGHT];
    const draw = () => {
      [...row.children].forEach((c, i) => {
        c.children[1].textContent = now[i];
        c.classList.toggle("wrong", now[i] !== RIGHT[i]);
      });
      const s = X.digitSum(now), one = X.toOne(s), wrong = now.filter((d, i) => d !== RIGHT[i]).length;
      say(says, `$4738 \\cdot 629$ must lead to $5$. The digits here give $${s}$, and that leads to $${one}$. ${one !== 5 ? "The clerk notices a mistake." : wrong ? `The clerk is content, and ${wrong === 1 ? "one digit is" : `$${wrong}$ digits are`} wrong.` : "The clerk is content, and rightly."}`);
    };
    RIGHT.forEach((_, i) => {
      const c = el('<div><button type="button">+</button><b></b><button type="button">−</button></div>');
      [1, 9].forEach((d, j) => {
        const b = c.children[2 * j];
        b.setAttribute("aria-label", `Digit ${i + 1} ${j ? "down" : "up"}`);
        b.addEventListener("click", () => ((now[i] = (now[i] + d) % 10), draw()));
      });
      row.append(c);
    });
    box.append(says, row, buttons([["The right result again", () => ((now = [...RIGHT]), draw())]]));
    draw();
  },

  both(box) {
    let right, wrong, done, good = 0, tried = 0;
    const says = line(), sheet = el('<p class="sheet"></p>');
    const next = () => {
      right = 100000 + any(800000);
      const kind = any(4), k = 1 + any(80), e = kind === 0 ? 9 * (11 * any(8) + 1 + any(10)) : kind === 1 ? 11 * (9 * any(8) + 1 + any(8)) : kind === 2 ? 99 * k : 99 * any(8) + [1, 10, 25, 40, 58, 70][any(6)];
      wrong = right + (any(2) ? e : -e);
      done = false;
      sheet.innerHTML = `${inline(`Right: $${spaced(right)}$`)}<br>${inline(`Written: $${spaced(wrong)}$`)}`;
      say(says, "Which check notices the mistake?");
    };
    const guess = (nine, eleven) => {
      const t = X.noticed(right, wrong), ok = t.nine === nine && t.eleven === eleven, d = Math.abs(right - wrong);
      if (!done) tried++, (good += ok);
      done = true;
      say(says, `${ok ? "Yes" : "No"}. The difference is $${d}$. It leaves $${d % 9}$ on division by $9$ and $${d % 11}$ on division by $11$. Right so far: $${good}$ of $${tried}$.`);
    };
    box.append(says, sheet, buttons([["Only the nines", () => guess(true, false)], ["Only the elevens", () => guess(false, true)], ["Both", () => guess(true, true)], ["None", () => guess(false, false)]]), buttons([["Another result", next]]));
    next();
  },

  coins(box) {
    let board, secret, start, turned;
    const says = line(), svg = used(box, "0 0 440 440", "A board with sixteen squares and a coin on each"), names = el("<div></div>");
    let numbers = false;
    const squares = Array.from({ length: 16 }, (_, i) => {
      const x = 20 + 100 * (i % 4), y = 20 + 100 * Math.floor(i / 4), g = group(svg);
      S("rect", { x, y, width: 100, height: 100, class: "square" }, g);
      S("circle", { cx: x + 50, cy: y + 50, r: 34, class: "coin" }, g);
      label(g, x + 50, y + 58, "", "tag face");
      label(g, x + 8, y + 22, "", "corner");
      press(g, "", () => {
        board[i] = !board[i];
        turned = turned.includes(i) ? turned.filter((j) => j !== i) : [...turned, i];
        draw();
      });
      return g;
    });
    const point = S("rect", { width: 88, height: 88, rx: 8, class: "points" }, svg);
    const draw = () => {
      const h = X.heard(board);
      squares.forEach((g, i) => {
        g.classList.toggle("heads", board[i]);
        g.classList.toggle("secret", i === secret);
        g.children[2].textContent = board[i] ? "H" : "T";
        g.children[3].textContent = numbers ? i.toString(2).padStart(4, "0") : i;
        g.setAttribute("aria-label", `Square ${i}, ${board[i] ? "heads" : "tails"}${i === secret ? ", the secret" : ""}`);
      });
      point.setAttribute("x", 26 + 100 * (h % 4));
      point.setAttribute("y", 26 + 100 * Math.floor(h / 4));
      const n = turned.length;
            say(says, `Your friend points to $${h}$, the square with the dashed line. ${!n ? `All coins lie as they did at the beginning.${h === secret ? " This is the secret already, but you must turn over one coin." : ""}` : n === 1 ? `The coin on $${turned[0]}$ lies differently from the beginning, no other. ${h === secret ? "And your friend is right." : `But the secret is $${secret}$.`}` : `$${n}$ coins lie differently from the beginning. Only one is allowed, but look around as long as you like.`}`);
    };
    const begin = () => {
      board = Array.from({ length: 16 }, () => Math.random() < 0.5);
            secret = any(16);
      start = [...board];
      turned = [];
      draw();
    };
    names.append(choice([[false, "Numbers"], [true, "Binary"]], false, (v) => ((numbers = v), draw())));
    box.append(says, buttons([["As at the beginning", () => ((board = [...start]), (turned = []), draw())], ["Another board", begin]]), names);
    begin();
  },

  faulty(box) {
    const N = 100, says = line(), svg = picture(box, "0 0 440 440", "A hundred detours"), tally = el('<p class="quiet tally"></p>');
    let c, faults, f, x = 0, asked, bare;
    const cells = Array.from({ length: N }, (_, r) => S("rect", { x: 22 + 40 * (r % 10), y: 22 + 40 * Math.floor(r / 10), width: 36, height: 36, rx: 5, class: "cell" }, svg));
    const paint = () => {
            const best = asked.size ? X.standing(asked.values()) : null;
      cells.forEach((k, r) => k.setAttribute("class", `cell ${asked.has(r) ? (asked.get(r) === best.value ? "cell--most" : "cell--other") : ""} ${bare && faults.has(r) ? "cell--fault" : ""}`));
      say(tally, !best ? "No detour yet. Each square is a number $r$." : `Detours so far: $${best.total}$. ${best.value === null ? "No value leads: several are equally frequent." : best.majority ? `More than half say $${best.value}$, namely $${best.count}$.` : `$${best.value}$ is the most frequent value, with $${best.count}$ detours, but these are not more than half.`}`);
    };
    const direct = () => say(says, `Asked directly, the machine says $f(${x}) = ${f[x]}$. It will say so each time.`);
    const over = (r) => {
      asked.set(r, X.detour(f, x, r));
      say(says, `Over $r = ${r}$: $f(${(x + r) % N}) - f(${r}) = ${f[(x + r) % N]} - ${f[r]}$, so $${asked.get(r)}$ on this clock.`);
    };
    const fresh = () => {
      asked = new Map();
      direct();
      paint();
    };
    const begin = () => {
      do c = 3 + any(95);
      while (c % 2 === 0 || c % 5 === 0);
      faults = new Map();
      while (faults.size < 5) faults.set(1 + any(99), 1 + any(99));
      f = X.machine(N, c, faults);
      bare = false;
      x = [...faults.keys()][0];
      dial.querySelector("input").value = x;
      fresh();
    };
    const dial = slider("The number $x$", 0, 99, 1, 0, (v) => ((x = v), fresh()));
    const one = () => {
      if (asked.size === N) return;
      let r;
      do r = any(N);
      while (asked.has(r));
      over(r);
      paint();
    };
    const every = () => {
      for (let r = 0; r < N; r++) asked.set(r, X.detour(f, x, r));
            say(says, "All hundred detours. The light squares do not say what more than half of them say.");
      paint();
    };
    const truth = () => {
      bare = true;
      paint();
      say(says, `The machine multiplies by $${c}$, so $h(${x}) = ${(c * x) % N}$. It is wrong at the five numbers with a dark frame.`);
    };
    box.append(says, tally, dial, buttons([["A detour", one], ["All detours", every], ["Show the truth", truth], ["Another machine", begin]]));
    begin();
  },

  table(box) {
    let f = Array(9).fill(0);
    const says = line(), row = el('<div class="nine"></div>'), svg = picture(box, "0 0 440 440", "The table of all pairs, with the failures");
    const cells = Array.from({ length: 81 }, (_, i) => S("rect", { x: 58 + 41 * (i % 9), y: 48 + 41 * Math.floor(i / 9), width: 38, height: 38, rx: 4 }, svg));
    for (let i = 0; i < 9; i++) {
      label(svg, 77 + 41 * i, 34, i, "small mid");
      label(svg, 34, 74 + 41 * i, i, "small mid");
      const b = el('<button type="button"></button>');
      b.addEventListener("click", () => ((f[i] = (f[i] + 1) % 3), draw()));
      row.append(b);
    }
    const draw = () => {
      cells.forEach((c, i) => c.setAttribute("class", X.fails(f, Math.floor(i / 9), i % 9) ? "fails" : "holds"));
      [...row.children].forEach((b, i) => {
        b.innerHTML = `<small>f(${i})</small> ${f[i]}`;
        b.className = `v${f[i]}`;
      });
            const n = X.failures(f), { d, all } = X.nearest(f), names = all.map((c) => `$${["0", "x", "2x"][c]}$`);
      const near = all.length === 1 ? `The nearest homomorphism, ${names[0]}, differs` : `The homomorphisms ${all.length === 2 ? names.join(" and ") : "$0$, $x$ and $2x$"} are equally near. Each differs`;
      say(says, n ? `The test fails for $${n}$ of $81$ pairs. ${near} at $${d}$ of $9$ places.` : `No failure. This is the homomorphism ${names[0]}.`);
    };
    box.append(says, row, buttons([["All $0$", () => ((f = Array(9).fill(0)), draw())], ["$f(x) = x$", () => ((f = f.map((_, x) => x % 3)), draw())], ["By chance", () => ((f = f.map(() => any(3))), draw())]]));
    draw();
  },

  forget(box) {
    let n = 4, p, first, stage, whole, seen, kept;
    const found = { 4: new Set(), 5: new Set() }, group_ = { 4: X.all(4), 5: X.all(5) };
    const says = line(), svg = used(box, "0 0 640 330", "Cards in a row, and a point for each move"), list = el('<p class="quiet list"></p>'), cards = group(svg), dots = group(svg);
    const draw = () => {
      cards.replaceChildren();
      dots.replaceChildren();
      const at = X.back(p), x0 = 320 - 45 * n;
      at.forEach((card, place) => {
        const g = group(cards, { class: `card${first === place ? " card--on" : ""}` }), x = x0 + 90 * place;
        S("rect", { x: x + 8, y: 10, width: 74, height: 96, rx: 8, class: "paper" }, g);
        label(g, x + 45, 68, card + 1, "tag number");
        label(cards, x + 45, 132, place + 1, "small mid");
        press(g, `Card ${card + 1} on place ${place + 1}`, () => {
          if (first === null) first = place;
          else {
            if (first !== place) (p = X.after(X.swap(n, first, place), p)), (stage = 0), talk();
            first = null;
          }
          draw();
        });
      });
      const w = p.join(""), per = n === 4 ? 12 : 24, step = 600 / per;
      group_[n].forEach((q, i) => {
        const v = q.join(""), cls = v === w && stage < 3 ? "me" : stage >= 1 && seen.includes(v) ? "look" : stage >= 2 && whole.has(v) ? "gone" : "free";
        S("circle", { cx: 20 + step * (i % per + 0.5), cy: 170 + (n === 4 ? 60 : 31) * Math.floor(i / per), r: n === 4 ? 13 : 8.5, class: `dot dot--${cls}` }, dots);
      });
    };
    const talk = () => {
      const total = group_[n].length;
      if (X.cycles(p).length === 0) say(says, "The cards lie in order. Press two cards, and they change places.");
      else if (!stage) say(says, `This is the move $${X.written(p)}$, one of $${total}$. Now forget it.`);
      else if (stage === 1) say(says, `With $${X.written(p)}$ goes every look of it. ${seen.length === 1 ? "There is only one." : `There are $${seen.length}$ looks.`}`);
      else say(says, `With the products there are $${whole.size}$ of $${total}$ moves that count as nothing. ${whole.size === total ? "Nothing is left to be seen." : `So $${total / whole.size}$ values are left.`}`);
      say(list, `Moves that count as nothing, found with $${n}$ cards: ${found[n].size ? [...found[n]].sort((a, b) => a - b).map((s) => `$${s}$`).join(", ") : "none yet"}.`);
    };
    const go = () => {
      if (!X.cycles(p).length) return say(says, "This is the move that does nothing. It always counts as nothing, and nothing else has to go with it. Press two cards first.");
      if (!stage) (seen = X.looks(p, group_[n])), (stage = 1);
      else if (stage === 1) (whole = X.products(seen, n)), found[n].add(whole.size), (stage = 2);
      talk();
      draw();
    };
    const begin = () => {
      p = X.still(n);
      first = null;
      stage = 0;
      seen = [];
      whole = new Set();
      talk();
      draw();
    };
    box.append(says, list, buttons([["Forget it, then all that follows", go], ["In order again", begin]]), choice([[4, "Four cards"], [5, "Five cards"]], n, (v) => ((n = v), begin())));
    begin();
  },

  program(box) {
    const pick = { a: [0, 1, 2], b: [0, 3, 1] }, on = { x: true, y: true };
    const says = line(), svg = picture(box, "0 0 640 330", "The way of the five cups through four visits"), rows = {}, set = el('<div class="set"></div>');
    const name = { a: "a", b: "b" };
    const draw = () => {
      svg.replaceChildren();
      const ok = pick.a.length === 3 && pick.b.length === 3;
      for (const k of ["a", "b"]) [...rows[k].children].forEach((b, i) => i < 5 && b.setAttribute("aria-pressed", pick[k].includes(i)));
      if (!ok) return say(says, "Each round needs three cups.");
      const a = X.round(5, pick.a), b = X.round(5, pick.b), way = X.visits(a, b, on.x, on.y);
      let where = X.still(5);
      const Y = (i) => 62 + 56 * i, xs = [70, 195, 320, 445, 570];
      way.forEach((m, j) => {
        const lit = j % 2 ? on.x : on.y;
        label(svg, (xs[j] + xs[j + 1]) / 2, 24, `${j % 2 ? "x" : "y"}: ${lit ? ["b⁻¹", "a⁻¹", "b", "a"][j] : "nothing"}`, "small mid");
        const next = where.map((i) => m[i]);
        where.forEach((i, cup) => S("path", { d: `M${xs[j]} ${Y(i)}C${xs[j] + 60} ${Y(i)} ${xs[j + 1] - 60} ${Y(next[cup])} ${xs[j + 1]} ${Y(next[cup])}`, class: `thread thread--${cup}` }, svg));
        where = next;
      });
      where.forEach((i, cup) => {
        for (const [x, y] of [[xs[0], Y(cup)], [xs[4], Y(i)]]) {
          S("circle", { cx: x, cy: y, r: 17, class: `cup cup--${cup}` }, svg);
          label(svg, x, y + 7, cup + 1, "tag tag--cup");
        }
      });
      const c = X.cycles(where), t = X.commutator(a, b), n = X.cycles(t);
      say(says, `$a = ${X.written(a)}$, $b = ${X.written(b)}$. ${!c.length ? "All cups are back in their places." : `The cups have made the move $${X.written(where)}$.`} ${on.x && on.y ? (!n.length ? "So one learns nothing here." : n.length === 1 ? "A round of three!" : "Something is left, but it is no round of three.") : ""}`);
    };
    for (const k of ["a", "b"]) {
      rows[k] = el('<div class="buttons cups"></div>');
      for (let i = 0; i < 5; i++) {
        const b = el(`<button type="button">${i + 1}</button>`);
        b.setAttribute("aria-label", `Cup ${i + 1} in the round ${name[k]}`);
        b.addEventListener("click", () => ((pick[k] = pick[k].includes(i) ? pick[k].filter((j) => j !== i) : [...pick[k], i].slice(-3)), draw()));
        rows[k].append(b);
      }
      const turn = el('<button type="button">The other way</button>');
      turn.addEventListener("click", () => (pick[k].reverse(), draw()));
      rows[k].append(turn);
      set.append(caption(`The round $${k}$:`), rows[k]);
    }
    for (const k of ["x", "y"]) set.append(caption(`The switch $${k}$:`), choice([[true, "On"], [false, "Off"]], true, (v) => ((on[k] = v), draw())));
    box.append(says, set);
    draw();
  },

  word(box) {
    let word = "a";
    const says = line(), text = el('<p class="spelt" aria-live="polite"></p>'), svg = picture(box, "0 0 640 170", "The path of the word"), MOST = 8;
    const sign = (l) => (l === l.toLowerCase() ? l : `${l.toLowerCase()}^{-1}`);
    const draw = (note = "") => {
      svg.replaceChildren();
      const defs = S("defs", {}, svg), n = word.length, x = (i) => 40 + (560 * i) / MOST;
      for (const c of ["a", "b"]) S("path", { d: "M0 0 9 4.5 0 9z", class: `tip--${c}` }, S("marker", { id: `head-${c}`, viewBox: "0 0 9 9", refX: 8, refY: 4.5, markerWidth: 13, markerHeight: 13, markerUnits: "userSpaceOnUse", orient: "auto" }, defs));
      for (let i = 1; i <= n; i++) {
        const l = word[n - i], k = l.toLowerCase(), fore = l === k, [u, v] = fore ? [x(i - 1) + 13, x(i) - 15] : [x(i) - 13, x(i - 1) + 15];
        S("line", { x1: u, y1: 90, x2: v, y2: 90, class: `go go--${k}`, "marker-end": `url(#head-${k})` }, svg);
        label(svg, (x(i) + x(i - 1)) / 2, 62, k, `tag tag--${k}`);
      }
      for (let i = 0; i <= n; i++) {
        S("circle", { cx: x(i), cy: 90, r: 9, class: i === 0 || i === n ? "end" : "spot" }, svg);
        label(svg, x(i), 128, i, "small mid");
      }
      say(text, n ? `$${[...word].map(sign).join("\\,")}$` : "The empty word");
      if (!n) return say(says, `${note}Nothing is written, and nothing is moved.`);
      const [a, b] = ["a", "b"].map((k) => X.complete(X.demands(word, k), n + 1));
      say(says, `${note}With $a = ${X.written(a, 0)}$ and $b = ${X.written(b, 0)}$ this word carries $0$ to $${n}$.`);
    };
    const add = (l) => {
      if (word.length === MOST && word[0] !== X.opposite(l)) return draw("No more room. ");
      const longer = word.length;
      word = X.inFront(word, l);
      draw(word.length < longer ? "Two letters were struck out. " : "");
    };
    box.append(says, text, caption("Put a letter in front:"), buttons([..."abAB"].map((l) => [`$${sign(l)}$`, () => add(l)])), buttons([["Take the first letter away", () => ((word = word.slice(1)), draw())], ["Begin again", () => ((word = ""), draw())]]));
    draw();
  },
};
