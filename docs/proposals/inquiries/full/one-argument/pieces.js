// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, line, buttons, choice, slider } from "../draw.js";
import * as X from "./math.js";

const button = (text, act, label) => {
  const b = el('<button type="button"></button>');
  b.textContent = text;
  if (label) b.setAttribute("aria-label", label);
  b.addEventListener("click", act);
  return b;
};
const colour = (name) => getComputedStyle(document.querySelector(".chapter")).getPropertyValue(name).trim();

export const pieces = {
  square(box) {
    let rule = "2x+3", T = [[3, 1, 4, 1, 5], [9, 2, 6, 5, 3], [5, 8, 9, 7, 9], [3, 2, 3, 8, 4], [6, 2, 6, 4, 3]];
    const grid = el('<div class="sq"></div>'), says = line();
    const cells = T.map((row, i) => {
      const r = row.map((_, k) => {
        const b = button("", () => ((T[i][k] = (T[i][k] + 1) % 10), draw()));
        b.addEventListener("keydown", (e) => /^\d$/.test(e.key) && ((T[i][k] = +e.key), draw()));
        return b;
      });
      grid.append(...r, button("copy", () => ((T[i] = X.changed(T, X.change[rule])), draw()), `Copy the new row into row ${i + 1}`));
      grid.lastChild.className = "sq__copy";
      return r;
    });
    const under = T.map(() => el("<output></output>"));
    grid.append(...under, el("<span></span>"));
    const draw = () => {
      const d = X.changed(T, X.change[rule]), at = X.agrees(T, d);
      cells.forEach((r, i) =>
        r.forEach((b, k) => {
          b.textContent = T[i][k];
          b.className = `${i === k ? "on" : ""}${i === at ? " row" : ""}${i === k && i === at ? " cross" : ""}`;
          b.setAttribute("aria-label", `Row ${i + 1}, column ${k + 1}: ${T[i][k]}`);
        }),
      );
      under.forEach((o, k) => ((o.textContent = d[k]), (o.className = at >= 0 ? "row" : "")));
      const near = Math.max(...T.map((r) => r.filter((x, k) => x === d[k]).length));
      says.textContent = at >= 0 ? `Row ${at + 1} agrees with the new row. It crosses the diagonal at a ${T[at][at]}.` : `The new row is not in the square. The best row agrees with it in ${near} of 5 places.`;
    };
    const names = { "2x+3": "$2x+3$", "9-x": "$9-x$", "x+1": "$x+1$", "3x+4": "$3x+4$" };
    box.append(
      el("<figcaption>Press a digit to make it larger by one. The diagonal is coloured, and the new row stands under the square.</figcaption>"),
      choice(Object.entries(names), rule, (v) => ((rule = v), draw())),
      grid,
      says,
    );
    draw();
  },

  rows(box) {
    const h = 9, w = 16;
    let name = "fractions", list = X.lists[name], put = 0;
    const grid = el('<div class="rows"></div>'), says = line();
    const cells = Array.from({ length: h + 1 }, (_, i) => {
      const label = el("<span></span>"), r = Array.from({ length: w }, () => el("<i></i>"));
      grid.append(label, ...r);
      label.textContent = i < h ? i + 1 : "?";
      return r;
    });
    const draw = () => {
      const d = X.missing(list);
      cells.forEach((r, i) =>
        r.forEach((c, k) => {
          const v = i < h ? list(i, k) : d(k);
          c.textContent = v;
          c.className = `${v ? "one" : ""}${i === k && i < h ? " on" : ""}${i === h ? " new" : ""}${i < Math.min(put, h) ? " put" : ""}`;
        }),
      );
      says.textContent = `${put ? `You have put ${put} ${put === 1 ? "row" : "rows"} on the list. ` : ""}The row underneath differs from row 1 at the place 1, from row 2 at the place 2, and so on for ever.`;
    };
    box.append(
      choice([["fractions", "Fractions, in base two"], ["multiples", "Multiples of 1, 2, 3, …"], ["coins", "Tossed coins"]], name, (v) => ((name = v), (list = X.lists[v]), (put = 0), draw())),
      grid,
      says,
      buttons([
        ["Put it on the list, at the top", () => ((list = X.onTop(X.missing(list), list)), put++, draw())],
        ["The old list again", () => ((list = X.lists[name]), (put = 0), draw())],
      ]),
    );
    draw();
  },

  clock(box) {
    const n = 8, table = X.programs.map((p, e) => Array.from({ length: n }, (_, x) => (p.unknown || p.never?.(x) ? null : X.run(e, x, 1e6))));
    let time = 1, at = [4, 5];
    const grid = el('<div class="clock"></div>'), says = line(), info = el('<p class="says clock__info" aria-live="polite"></p>');
    grid.append(el("<b></b>"), ...Array.from({ length: n }, (_, x) => el(`<b>${x}</b>`)));
    const cells = table.map((row, e) => {
      const r = row.map((_, x) => button("", () => ((at = [e, x]), draw())));
      grid.append(el(`<b>${e}</b>`), ...r);
      return r;
    });
    const last = Array.from({ length: n }, () => el("<output></output>"));
    grid.append(el("<b>+1</b>"), ...last);
    const seen = (e, x) => table[e][x] && table[e][x].steps <= time;
    const draw = () => {
      let full = 0;
      cells.forEach((r, e) =>
        r.forEach((b, x) => {
          const s = seen(e, x);
          full += !!s;
          b.textContent = s ? table[e][x].answer : "";
          b.className = `${e === x ? "on" : ""}${s ? "" : " wait"}`;
          b.setAttribute("aria-pressed", e === at[0] && x === at[1]);
          b.setAttribute("aria-label", `Program ${e} on ${x}: ${s ? table[e][x].answer : "still at work"}`);
        }),
      );
      last.forEach((o, x) => ((o.textContent = seen(x, x) ? table[x][x].answer + 1 : ""), (o.className = seen(x, x) ? "" : "wait")));
      says.textContent = `After ${time.toLocaleString("en")} ${time === 1 ? "step" : "steps"}, ${full} of 64 cells have an answer.`;
      const [e, x] = at, p = X.programs[e];
      info.innerHTML = inline(`**Program ${e}, given $${x}$.** ${p.says} *${seen(e, x) ? `The answer is ${table[e][x].answer}, after ${table[e][x].steps} ${table[e][x].steps === 1 ? "step" : "steps"}.` : table[e][x] ? "It is still at work." : `It is still at work. ${p.now(x)}`}*`);
    };
    box.append(
      el("<figcaption>The rows are the programs, the columns the numbers that they are given. The last row is the diagonal plus one. Press a cell to read what happens there.</figcaption>"),
      slider("The clock", 0, 24, 1, 0, (v) => ((time = Math.round(10 ** (v / 4))), draw())),
      says,
      grid,
      info,
    );
    draw();
  },

  beaver(box) {
    let code, limit;
    const canvas = el('<canvas width="640" height="400" role="img" aria-label="The tape, one line for each step"></canvas>');
    const table = el('<div class="tape"></div>'), says = line();
    const options = (n) => [0, 1].flatMap((w) => ["L", "R"].flatMap((m) => [...Array.from({ length: n }, (_, i) => String.fromCharCode(65 + i)), "Z"].map((q) => `${w}${m}${q}`)));
    const word = (c) => `${c[0]} ${c[1] === "L" ? "←" : "→"} ${c[2] === "Z" ? "stop" : c[2]}`;
    const show = () => {
      const machine = X.parseMachine(code), r = X.work(machine, limit), rows = Math.min(r.steps, 20000) + 1;
      const g = canvas.getContext("2d"), H = Math.min(rows, 400), short = X.work(machine, rows - 1), wide = Math.max(short.high - short.low + 3, 12);
      canvas.height = 400;
      g.fillStyle = "#fff";
      g.fillRect(0, 0, 640, 400);
      const size = Math.min(640 / wide, rows <= 60 ? 400 / Math.max(rows, 8) : 640), left = (640 - size * wide) / 2, high = rows <= 60 ? Math.min(size, 400 / rows) : 400 / H;
      const ink = colour("--you"), gold = colour("--gold");
      let drawn = -1;
      X.work(machine, rows - 1, (tape, at, state, t) => {
        const y = Math.floor((t * H) / rows);
        if (y === drawn) return;
        drawn = y;
        g.fillStyle = ink;
        for (let i = short.low; i <= short.high; i++) if (tape[i]) g.fillRect(left + (i - short.low + 1) * size, y * high, Math.max(size, 0.7), Math.max(high, 0.7) + 0.3);
        g.fillStyle = gold;
        g.fillRect(left + (at - short.low + 1) * size, y * high, Math.max(size, 2), Math.max(high, 1));
      });
      const count = r.steps.toLocaleString("en");
      says.textContent = `${r.stopped ? `It stops after ${count} ${r.steps === 1 ? "step" : "steps"}, with ${r.ones} ${r.ones === 1 ? "one" : "ones"} on the tape.` : `After ${count} steps it is still at work.`}${r.steps > 20000 ? " The picture shows the first 20,000 steps." : ""}`;
    };
    const load = (c) => {
      code = c;
      const rows = c.split("_");
      limit = c === X.known[5] ? 6e7 : 1e5;
      table.replaceChildren(el("<b></b>"), el("<b>reads 0</b>"), el("<b>reads 1</b>"));
      rows.forEach((r, i) => {
        table.append(el(`<b>${String.fromCharCode(65 + i)}</b>`));
        for (const s of [0, 1]) {
          const now = r.slice(3 * s, 3 * s + 3);
          const pick = el(`<select aria-label="State ${String.fromCharCode(65 + i)}, reads ${s}">${options(rows.length).map((o) => `<option value="${o}"${o === now ? " selected" : ""}>${word(o)}</option>`).join("")}</select>`);
          pick.addEventListener("change", () => {
            const all = code.split("_").map((x) => [x.slice(0, 3), x.slice(3)]);
            all[i][s] = pick.value;
            code = all.map((x) => x.join("")).join("_");
            limit = code === X.known[5] ? 6e7 : 1e5;
            show();
          });
          table.append(pick);
        }
      });
      show();
    };
    const side = el("<div></div>");
    side.append(
      el("<figcaption>Each entry says what to write, where to go, and which state comes next. In the picture every line is one step, from top to bottom. Ones are dark, and the machine is yellow.</figcaption>"),
      buttons([
        ["A new one with 2 states", () => load("1RB1RA_1LA1RB")],
        ["with 3 states", () => load("1RB1RA_1LC0RB_1LA1RC")],
        ...[3, 4, 5].map((n) => [`The slowest with ${n}`, () => load(X.known[n])]),
        ["One with 6 states", () => load(X.known[6])],
      ]),
      says,
      table,
    );
    box.append(canvas, side);
    load("1RB1RA_1LA1RB");
  },

  twice(box) {
    const field = el('<label class="prog"><span>The program</span><input type="text" autocomplete="off" autocapitalize="off" spellcheck="false"></label>'), input = field.querySelector("input");
    const out = el('<div class="prog__out" aria-live="polite"></div>'), aims = el('<ul class="aims"></ul>'), done = new Set();
    input.value = "loud twice “hello”";
    const draw = () => {
      const r = X.print(input.value);
      out.replaceChildren();
      if (r.wrong) out.append(Object.assign(el("<p></p>"), { textContent: r.wrong }));
      else {
        let t = r.text;
        const step = (name, s) => {
          const p = el("<p><span></span> <b></b></p>");
          p.firstChild.textContent = name;
          p.lastChild.textContent = X.curly(s);
          out.append(p);
        };
        step("the text", t);
        for (const w of [...r.words].reverse()) step(w, (t = X.commands[w](t)));
        X.aims.forEach(([, f], i) => r.words.length && f(r.program) === r.out && done.add(i));
      }
      aims.replaceChildren(...X.aims.map(([name], i) => el(`<li class="${done.has(i) ? "done" : ""}">${done.has(i) ? "Found: a" : "A"} program that prints ${name}</li>`)));
    };
    input.addEventListener("input", draw);
    box.append(
      field,
      buttons([...Object.keys(X.commands).map((c) => [c, () => ((input.value = `${c} ${input.value}`), draw())]), ["Begin again", () => ((input.value = "“hello”"), draw())]]),
      out,
      aims,
    );
    draw();
  },

  printer(box) {
    const on = new Set(), says = line(), sheet = el('<div class="sheet"></div>');
    const rows = X.sentences.map((s) => {
      const b = button("", () => (on.has(s) ? on.delete(s) : on.add(s), draw()));
      sheet.append(b);
      return b;
    });
    const draw = () => {
      let lies = 0, left = 0;
      X.sentences.forEach((s, i) => {
        const t = X.isTrue(s, on), p = on.has(s);
        lies += p && !t;
        left += !p && t;
        rows[i].innerHTML = `<b></b><span>${t ? "true" : "false"}</span><span>${p ? "printed" : "not printed"}</span>`;
        rows[i].firstChild.textContent = X.curly(s);
        rows[i].className = t === p ? "" : "wrong";
        rows[i].setAttribute("aria-pressed", p);
      });
      says.textContent = `${lies} false ${lies === 1 ? "sentence is" : "sentences are"} printed. ${left} true ${left === 1 ? "sentence is" : "sentences are"} not printed.`;
    };
    box.append(el("<figcaption>Press a sentence to have it printed, or not.</figcaption>"), sheet, says);
    draw();
  },

  meet(box) {
    const names = Object.keys(X.players), found = {};
    let a = "Fair", b = "Fair";
    const why = {
      "Kind Kind": "Neither of them looks at the other.",
      "Hard Kind": "Kind does not look whom it has before it.",
      "Fair Kind": "It is easily proved that Kind cooperates. So Fair does, too.",
      "Kind Lenient": "There is no proof that Kind refuses. So Lenient cooperates.",
      "Hard Hard": "Neither of them looks at the other.",
      "Fair Hard": "There is no proof that Hard cooperates, because it does not. So Fair refuses.",
      "Hard Lenient": "It is easily proved that Hard refuses. So Lenient refuses, too.",
      "Fair Fair": "Each has found a proof that the other one cooperates.",
      "Lenient Lenient": "Each has found a proof that the other one refuses.",
      "Fair Lenient": "Fair has found no proof that Lenient cooperates. Lenient has found no proof that Fair refuses.",
    };
    const says = line(), grid = el('<div class="meet"></div>');
    const word = (x) => (x ? "cooperates" : "refuses");
    const draw = () => {
      grid.replaceChildren(el("<b></b>"), ...names.map((n) => el(`<b>${n}</b>`)));
      for (const p of names) {
        grid.append(el(`<b>${p}</b>`));
        for (const q of names) {
          const v = found[`${p} ${q}`];
          grid.append(el(`<span class="${v === undefined ? "" : v ? "yes" : "no"}${(p === a && q === b) || (p === b && q === a) ? " now" : ""}">${v === undefined ? "" : word(v)}</span>`));
        }
      }
    };
    const clear = () => ((says.textContent = `${a} meets ${b}. What will they do?`), draw());
    const go = () => {
      const [x, y] = X.meet(a, b, 40).map((s) => s.at(-1));
      found[`${a} ${b}`] = x;
      found[`${b} ${a}`] = y;
      says.textContent = `${a === b ? `Both ${x ? "cooperate" : "refuse"}.` : `${a} ${word(x)}, ${b} ${word(y)}.`} ${why[[a, b].sort().join(" ")]}`;
      draw();
    };
    const one = el('<div class="set"><span>One player</span></div>'), two = el('<div class="set"><span>The other</span></div>');
    one.append(choice(names.map((n) => [n, n]), a, (v) => ((a = v), clear())));
    two.append(choice(names.map((n) => [n, n]), b, (v) => ((b = v), clear())));
    box.append(one, two, buttons([["Let them meet", go]]), says, el("<figcaption>The table says what the player on the left does when it meets the one above.</figcaption>"), grid);
    clear();
  },
};
