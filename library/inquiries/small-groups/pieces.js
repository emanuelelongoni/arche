// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const label = (to, [x, y], text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const spaced = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, "\\,");
const round = (c, r, k, n) => [c[0] + r * Math.sin((2 * Math.PI * k) / n), c[1] - r * Math.cos((2 * Math.PI * k) / n)];

export const pieces = {
  mattress(box) {
    let kind = "mattress", at, move, season, seen;
    const svg = picture(box, "0 0 640 330", "The thing as it lies now, and the four positions"), says = line();
    const does = el('<div class="does"></div>'), row = buttons([["Three months later", () => next()], ["Begin again", () => begin()]]);
    const thing = (to, x, cx, cy, u, big) => {
      const g = S("g", { transform: `translate(${cx} ${cy})` }, to);
      if (kind === "mattress") {
        S("rect", { x: -u, y: -1.5 * u, width: 2 * u, height: 3 * u, rx: u / 6, class: x & 2 ? "under" : "upper" }, g);
        const end = x & 1 ? 1 : -1; // where the marked end lies
        S("rect", { x: -0.8 * u, y: end < 0 ? -1.35 * u : 0.95 * u, width: 1.6 * u, height: 0.4 * u, rx: 2, class: "tab" }, g);
        if (big) label(g, [0, 8], x & 2 ? "side B up" : "side A up", "tag tag--on");
      } else {
        const t = S("g", { transform: `rotate(${90 * x})` }, g);
        S("rect", { x: -1.2 * u, y: -1.2 * u, width: 2.4 * u, height: 2.4 * u, rx: u / 6, class: "upper" }, t);
        S("rect", { x: -0.6 * u, y: -1.08 * u, width: 1.2 * u, height: 0.36 * u, rx: 2, class: "tab" }, t);
      }
    };
    const draw = () => {
      svg.replaceChildren();
      thing(svg, at, 130, 160, 80, true);
      label(svg, [130, 316], season ? `after ${season} ${season === 1 ? "move" : "moves"}` : "at the beginning", "small mid");
      for (let x = 0; x < 4; x++) {
        const g = S("g", { class: seen.has(x) ? "had" : "nothad" }, svg);
        thing(g, x, 320 + 85 * x, 150, 31);
        label(svg, [320 + 85 * x, 238], seen.has(x) ? "had" : "not yet", "small mid");
      }
    };
    const next = () => {
      at = X.things[kind].go(at, X.things[kind].moves[move][1]);
      season++;
      seen.add(at);
      draw();
      say(says, seen.size === 4 ? (at ? "All four positions have been used, always with the same instruction." : `It lies as at the beginning, after ${season} moves. All four positions have been used.`) : at ? `${seen.size} of the four positions have been used.` : `It lies as at the beginning, after ${season} moves. Only ${seen.size} positions have been used, and it will go on like this.`);
    };
    const begin = () => {
      at = X.things[kind].start;
      season = 0;
      seen = new Set([at]);
      draw();
      say(says, "The note on the wall says what you have chosen.");
    };
    const menu = () => {
      move = 0;
      does.replaceChildren(choice(X.things[kind].moves.map(([t], i) => [i, t]), 0, (v) => ((move = v), begin())));
    };
    box.append(says, row, does, choice([["mattress", "Mattress"], ["seat", "Seat of a chair"]], kind, (v) => ((kind = v), menu(), begin())));
    menu();
    begin();
  },

  rings(box) {
    let q = 5, t = 2;
    const svg = picture(box, "0 0 640 600", "Three rings of points with arrows, and the first ring met again"), says = line(), place = el("<div></div>");
    const draw = () => {
      svg.replaceChildren();
      const defs = S("defs", {}, svg);
      for (const c of ["on", "ok", "no"]) S("path", { d: "M0 0 9 4.5 0 9z", class: `tip tip--${c}` }, S("marker", { id: `tip-${c}`, viewBox: "0 0 9 9", refX: 8, refY: 4.5, markerWidth: 13, markerHeight: 13, markerUnits: "userSpaceOnUse", orient: "auto" }, defs));
      const step = [1, t, (t * t) % q, X.power(t, 3, q)], fits = step[3] === 1;
      step.forEach((d, j) => {
        const C = [165 + 310 * (j % 2), 130 + 300 * (j > 1)], cls = j < 3 ? "on" : fits ? "ok" : "no";
        for (let k = 0; k < q; k++) {
          // both directions between two points are drawn a little apart
          const a = round(C, 105, k, q), b = round(C, 105, k + d, q), l = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / l, (b[1] - a[1]) / l];
          S("line", { x1: a[0], y1: a[1], x2: b[0] - 9 * u[0], y2: b[1] - 9 * u[1], class: `go go--${cls}`, "marker-end": `url(#tip-${cls})` }, svg);
        }
        for (let k = 0; k < q; k++) S("circle", { ...(([cx, cy]) => ({ cx, cy }))(round(C, 105, k, q)), r: 7, class: j < 3 ? "spot" : "spot spot--again" }, svg);
        label(svg, [C[0], C[1] + 142], ["powers of a", "one b", "two b", "three b: the first again"][j], "small mid");
      });
      say(says, `The arrows go $${step.slice(0, 3).join(", ")}$ hours on the three rings, and then $${t}^3 = ${t ** 3}$, which leaves $${step[3]}$. ${fits ? (t === 1 ? "It closes. But nobody sees anything special: this is a pair of clocks." : "It closes, and $b$ sees the clock in another way.") : "On the first ring it was $1$. So the rings contradict each other."}`);
    };
    const dial = () => {
      place.replaceChildren(choice(Array.from({ length: q - 1 }, (_, i) => [i + 1, `$${i + 1}$`]), t, (v) => ((t = v), draw())));
      place.prepend(caption("The number $t$:"));
    };
    box.append(says, caption("Hours on the clock:"), choice([5, 7, 11, 13].map((n) => [n, `$${n}$`]), q, (v) => ((q = v), (t = 2), dial(), draw())), place);
    dial();
    draw();
  },

  clubs(box) {
    let club = [];
    const C = [320, 190], svg = used(box, "0 0 640 380", "Seven friends in a circle"), under = group(svg), over = group(svg), says = line();
    const pick = (k) => {
      club = club.includes(k) ? club.filter((x) => x !== k) : club.length === 3 ? [k] : [...club, k];
      draw();
    };
    const spots = Array.from({ length: 7 }, (_, k) => {
      const [x, y] = round(C, 145, k, 7), g = group(over);
      S("circle", { cx: x, cy: y, r: 23, class: "friend" }, g);
      label(g, [x, y + 7], String(k), "tag tag--friend");
      press(g, `Friend ${k}`, () => pick(k));
      return g;
    });
    const draw = () => {
      under.replaceChildren();
      spots.forEach((g, k) => (g.classList.toggle("in", club.includes(k)), g.setAttribute("aria-pressed", club.includes(k))));
      if (club.length < 3) return say(says, club.length ? `$${club.length}$ of three members.` : "Choose three members for the first club.");
      const good = X.distances(club, 7).every((d) => d === 1);
      for (let k = 0; k < 7; k++) S("polygon", { points: club.map((x) => round(C, 145, x + k, 7).join()).join(" "), class: `club${k ? "" : " club--first"}` }, under);
      const d = X.distances(club, 7).slice(0, 3);
      say(says, good ? "Seven clubs, and any two friends meet in exactly one of them." : `Friends at the distance $1$ meet in $${d[0]}$, at the distance $2$ in $${d[1]}$, at the distance $3$ in $${d[2]}$ of the seven clubs.`);
    };
    box.append(says);
    draw();
  },

  numbers(box) {
    const grid = el('<div class="grid"></div>'), says = line(), right = new Set(), wrong = new Set(), N = 60;
    let shown = false;
    const why = (n) => {
      const s = X.spoil(n);
      if (!s) return n === 1 ? "$1$: only the group that does nothing." : `$${n}${X.factors(n).length > 1 ? ` = ${X.factors(n).join(" \\cdot ")}` : ""}$ has only one kind, the clock.`;
      const f = `$${n} = ${X.factors(n).join(" \\cdot ")}$`;
      return s.square ? `${f}. The square of $${s.square}$ divides it, so $Z_{${s.square}} \\times ${n === s.square ** 2 ? `Z_{${s.square}}` : `Z_{${n / s.square}}`}$ is a second kind.` : `${f}, and $${s.small}$ divides $${s.large} - 1$. So there is a second kind.`;
    };
    const paint = () => {
      [...grid.children].forEach((b, i) => {
        const n = i + 1, calm = !X.spoil(n);
        b.className = right.has(n) || (shown && calm) ? "calm" : wrong.has(n) || shown ? "many" : "";
      });
      const all = Array.from({ length: N }, (_, i) => i + 1).filter((n) => !X.spoil(n)).length;
      tally.textContent = `${right.size} of the ${all} numbers up to ${N} with only one kind found, ${wrong.size} wrong`;
    };
    const tally = el('<p class="quiet tally"></p>');
    for (let n = 1; n <= N; n++) {
      const b = el(`<button type="button">${n}</button>`);
      b.addEventListener("click", () => {
        (X.spoil(n) ? wrong : right).add(n);
        say(says, why(n));
        paint();
      });
      grid.append(b);
    }
    say(says, "Which numbers leave no choice?");
    box.append(says, tally, grid, buttons([["Show all", () => ((shown = true), paint())], ["Begin again", () => ((shown = false), right.clear(), wrong.clear(), say(says, "Which numbers leave no choice?"), paint())]]));
    paint();
  },

  half(box) {
    let m = 4, t = 1, c = 0;
    const found = {}, says = line(), beads = el('<div class="beads"></div>'), place = el("<div></div>"), list = el('<p class="quiet list"></p>');
    const names = (n) => Array.from({ length: n }, (_, i) => [i, `$${i}$`]);
    const draw = () => {
      const seen = (t * t) % m;
      beads.replaceChildren();
      if (!X.halfWorks(m, t, c)) {
        say(says, seen !== 1 ? `Seen twice, $a$ has become $a^{${t * t}}$${t * t >= m ? ` $= a^{${seen}}$` : ""}. But $b^2$ is a power of $a$, and from there $a$ looks like $a$. A contradiction.` : `Seen from $b$, the square $b^2 = a^{${c}}$ becomes $a^{${t * c}}${t * c >= m ? ` = a^{${(t * c) % m}}` : ""}$. But $b$ sees its own square as it is. A contradiction.`);
      } else {
        const T = X.half(m, t, c), o = X.orders(T), kind = X.KINDS[X.profile(T)];
        (found[m] ??= new Set()).add(kind);
        for (const [text, from] of [["The clock", 0], ["The other half", m]]) {
          const row = el(`<div><span>${text}</span></div>`);
          for (let x = from; x < from + m; x++) row.append(el(`<i class="o o${o[x]}">${o[x]}</i>`));
          beads.append(row);
        }
        say(says, `This is ${kind}. The numbers are the orders of the elements.`);
      }
      say(list, `Found with $${2 * m}$ elements: ${found[m]?.size ? [...found[m]].join(", ") : "nothing yet"}.`);
    };
    const dial = () => place.replaceChildren(caption("What $b$ sees, $t$:"), choice(names(m).slice(1), t, (v) => ((t = v), draw())), caption("What is left over, $c$:"), choice(names(m), c, (v) => ((c = v), draw())));
    box.append(says, beads, list, caption("Hours on the clock:"), choice([[4, "$m = 4$"], [6, "$m = 6$"]], m, (v) => ((m = v), (t = 1), (c = 0), dial(), draw())), place);
    dial();
    draw();
  },

  box(box) {
    const N = "KLMPRSTU";
    let T, first, asked, done;
    const says = line(), keys = el('<div class="keys"></div>'), table = el('<div class="asked"></div>'), guess = el('<div class="buttons"></div>');
    const order = () => {
      const p = [0, 1, 2, 3, 4, 5, 6, 7];
      for (let i = 7; i; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        [p[i], p[j]] = [p[j], p[i]];
      }
      return p;
    };
    const paint = () => {
      [...keys.children].forEach((b, i) => b.setAttribute("aria-pressed", first === i));
      table.replaceChildren(...Array.from({ length: 81 }, (_, i) => {
        const x = Math.floor(i / 9) - 1, y = (i % 9) - 1;
        return el(`<span class="${x < 0 || y < 0 ? "head" : ""}">${x < 0 && y < 0 ? "" : x < 0 ? N[y] : y < 0 ? N[x] : asked.has(`${x},${y}`) ? N[T[x][y]] : ""}</span>`);
      }));
    };
    const begin = () => {
      T = X.rename(X.EIGHT[Math.floor(Math.random() * 5)], order());
      first = null;
      asked = new Set();
      done = false;
      say(says, "Press one button and then another one, or the same one again.");
      paint();
    };
    [...N].forEach((n, i) => {
      const b = el(`<button type="button">${n}</button>`);
      b.addEventListener("click", () => {
        if (first === null) (first = i), say(says, `${n}, and then?`);
        else {
          asked.add(`${first},${i}`);
          say(says, `${N[first]} and ${n} together are ${N[T[first][i]]}. Questions so far: $${asked.size}$.`);
          first = null;
        }
        paint();
      });
      keys.append(b);
    });
    for (const [profile, kind] of Object.entries(X.KINDS).slice(0, 5)) {
      const b = el(`<button type="button">${inline(kind)}</button>`);
      b.addEventListener("click", () => {
        const right = X.profile(T) === profile;
        say(says, right ? `Yes, it is ${kind}. ${done ? "" : `You asked $${asked.size}$ ${asked.size === 1 ? "question" : "questions"}.`}` : `No, it is not ${kind}.`);
        if (right) done = true;
      });
      guess.append(b);
    }
    box.append(says, keys, table, caption("In the row of the first and the column of the second stands the product. Who is it?"), guess, buttons([["Another box", () => begin()]]));
    begin();
  },

  switches(box) {
    let rule = [0, 0, 0], v = 0, w = 0, word = "";
    const found = new Set(), svg = used(box, "0 0 640 230", "Two switches and a lamp"), says = line(), list = el('<p class="quiet list"></p>');
    const at = (i, j) => (i === j ? rule[i] : rule[2]);
    const knobs = [0, 1].map((i) => {
      const g = group(svg), x = 130 + 190 * i;
      S("rect", { x: x - 42, y: 40, width: 84, height: 140, rx: 12, class: "case" }, g);
      const k = S("rect", { x: x - 30, width: 60, height: 58, rx: 8, class: "knob" }, g);
      label(g, [x, 212], "xy"[i], "tag");
      press(g, `Switch ${"xy"[i]}`, () => {
        w ^= X.carry(2, at)(v, 1 << i);
        v ^= 1 << i;
        word += "xy"[i];
        draw();
      });
      return k;
    });
    const lamp = S("circle", { cx: 520, cy: 108, r: 52, class: "bulb" }, svg);
    label(svg, [520, 212], "lamp", "small mid");
    const draw = () => {
      knobs.forEach((k, i) => k.setAttribute("y", (v >> i) & 1 ? 52 : 110));
      lamp.classList.toggle("bulb--lit", !!w);
      const T = X.lamps(2, 1, at), kind = X.KINDS[X.profile(T)];
      found.add(kind);
      if (word.length > 24) word = word.slice(-24);
      const home = word && !v ? (w ? " Both switches are back, and the lamp has changed." : " All is as at the beginning.") : "";
      say(says, word ? `Pressed: ${word}.${home}` : "Press the switches.");
      say(list, `With this rule the group is ${kind}. Met so far: ${[...found].join(", ")}.`);
    };
    const part = (text, i) => {
      const d = el('<div class="part"></div>');
      d.append(caption(text), choice([[0, "nothing"], [1, "the lamp changes"]], 0, (x) => ((rule[i] = x), (v = w = 0), (word = ""), draw())));
      return d;
    };
    const parts = el('<div class="parts"></div>');
    parts.append(part("$x$ pressed while $x$ is up:", 0), part("$y$ pressed while $y$ is up:", 1), part("$x$ pressed while $y$ is up:", 2));
    box.append(says, buttons([["All down and dark", () => ((v = w = 0), (word = ""), draw())]]), list, parts);
    draw();
  },

  billions(box) {
    let n = 10, r = 6;
    const says = line(), sheet = el('<div class="sheet"></div>'), svg = picture(box, "0 0 640 250", "The number of kinds for each division into switches and lamps"), place = el("<div></div>");
    const digits = (x) => (x > 10n ** 15n ? `${((d) => `${d[0]}{.}${d.slice(1, 4)} \\cdot 10^{${d.length - 1}}`)(String(x))}` : spaced(x));
    const draw = () => {
      svg.replaceChildren();
      const s = n - r, c = X.count(r, s), W = 600 / (n - 1), most = Math.max(1, ...Array.from({ length: n - 1 }, (_, i) => String(X.count(i + 1, n - i - 1).least).length));
      for (let k = 1; k < n; k++) {
        const x = 20 + (k - 1) * W, least = X.count(k, n - k).least, h = least ? (170 * String(least).length) / most : 0;
        S("rect", { x: x + 4, y: 200 - h, width: W - 8, height: Math.max(h, 1.5), class: k === r ? "bar bar--on" : "bar" }, svg);
        label(svg, [x + W / 2, 224], `${k}+${n - k}`, "small mid");
      }
      label(svg, [320, 246], "switches + lamps, and how many digits the number of kinds has", "small mid under-bars");
      sheet.replaceChildren(...[["Full rules", c.full], ["Ways to name", c.called], ["So at least this many kinds", c.least]].map(([a, b]) => el(`<p><span>${a}</span><b>${inline(`$${digits(b)}$`)}</b></p>`)));
      const all = Array.from({ length: n - 1 }, (_, i) => X.count(i + 1, n - i - 1).least).reduce((a, b) => a + b);
      say(says, `${c.least ? "" : "There are more lamps than decisions, so no rule is full. "}All divisions of $${n}$ together: at least $${digits(all + 1n)}$ ${X.known[n] ? `of the $${spaced(X.known[n])}$ ` : ""}kinds with $2^{${n}}$ elements.`);
    };
    const dial = () => place.replaceChildren(slider("Switches", 1, n - 1, 1, r, (v) => ((r = v), draw())));
    box.append(sheet, says, slider("$n$", 3, 12, 1, n, (v) => ((n = v), (r = Math.max(1, Math.round((2 * v) / 3) - (v === 10 ? 1 : 0))), dial(), draw())), place);
    dial();
    draw();
  },
};
