// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group, grip, slider, focused, num } from "../draw.js";
import * as X from "./math.js";

const tex = ([p, q]) => (q === 1 ? `${p}` : p < 0 ? `-\\frac{${-p}}{${q}}` : `\\frac{${p}}{${q}}`);
const plain = ([p, q]) => (q === 1 ? `${p}` : `${p}/${q}`).replace("-", "−");
const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: cls }, svg).textContent = text);

export const pieces = {
  guess(box) {
    let who = "ada", l = null, u = null, found = null, log = [];
    const svg = picture(box, "0 0 640 128", "The line from minus 2 to 5, and the part that is still possible"), says = line(), told = el('<p class="lg-log"></p>');
    const x = (v) => 20 + (600 * (Math.max(-2, Math.min(5, v)) + 2)) / 7;
    const free = S("rect", { y: 34, height: 34, class: "lg-free" }, svg);
    S("line", { x1: 8, x2: 632, y1: 68, y2: 68, class: "lg-line" }, svg);
    for (let v = -2; v <= 5; v++) S("line", { x1: x(v), x2: x(v), y1: 62, y2: 74, class: "lg-line" }, svg), word(svg, x(v), 100, v < 0 ? `−${-v}` : v, "lg-no");
    const mark = S("path", { class: "lg-mark" }, svg);
    const pick = (label, from, to, at) => {
      const s = el(`<select aria-label="${label}">${Array.from({ length: to - from + 1 }, (_, i) => `<option value="${from + i}"${from + i === at ? " selected" : ""}>${from + i < 0 ? "−" + -(from + i) : from + i}</option>`).join("")}</select>`);
      return s;
    };
    const top = pick("Above the line", -20, 60, 3), low = pick("Under the line", 1, 40, 2), own = el('<div class="pick lg-own"><span>Your question</span></div>');
    own.append(top, el("<span>/</span>"), low);
    const ask = (m) => {
      if (found) return;
      const a = X.players[who](...m), name = `$${tex(m)}$`;
      if (a === 0) found = m;
      else if (a > 0 && (!l || X.less(l, m))) l = m;
      else if (a < 0 && (!u || X.less(m, u))) u = m;
      log.unshift(`${name}? ${a ? `"${a > 0 ? "Higher" : "Lower"}."` : "**That is it.**"}`);
      draw();
    };
    const row = buttons([["Ask your question", () => ask([+top.value, +low.value])], ["Ask the simplest that fits", () => ask(X.between(l, u))], ["Ask ten times the simplest", () => { for (let i = 0; i < 10 && !found && X.between(l, u)[1] < 1e6; i++) ask(X.between(l, u)); }]]);
    own.append(row.children[0]);
    const again = () => ((l = u = found = null), (log = []), draw());
    const draw = () => {
      const a = found ? found[0] / found[1] : l ? l[0] / l[1] : -9, b = found ? a : u ? u[0] / u[1] : 9;
      free.setAttribute("x", x(a) - (x(b) - x(a) < 3 ? 1.5 : 0));
      free.setAttribute("width", Math.max(3, x(b) - x(a)));
      const m = found ?? X.between(l, u), far = m[1] >= 1e6;
      mark.setAttribute("d", `M${x(m[0] / m[1])} 30l-8 -14h16z`);
      row.querySelectorAll("button").forEach((k) => (k.disabled = !!found || far));
      own.querySelector("button").disabled = !!found;
      const name = who[0].toUpperCase() + who.slice(1);
      const range = l && u ? `Above $${tex(l)}$ and below $${tex(u)}$.` : l ? `Above $${tex(l)}$.` : u ? `Below $${tex(u)}$.` : "Nothing is known yet.";
      says.innerHTML = inline(found ? `**${name} has the number $${tex(m)}$.** It took ${log.length} ${log.length === 1 ? "question" : "questions"}.` : `${range} ${far ? `Still there are fractions that fit, but the simplest one is now too long to write here. ${name} has not contradicted a single answer.` : `The simplest fraction that fits is $${tex(m)}$.`}`);
      told.innerHTML = inline(log.length ? log.slice(0, 4).join("&nbsp; ").replace(/&nbsp;/g, " ") : "Ask something.");
    };
    box.append(choice([["ada", "Ada"], ["bo", "Bo"], ["cem", "Cem"], ["dana", "Dana"]], "ada", (k) => ((who = k), again())), says, own, row, told, buttons([["Begin again", again]]));
    draw();
  },

  race(box) {
    let a = "thousand", b = "x", e = 1;
    const svg = picture(box, "0 0 640 340", "Two growing quantities over time, each step of the scale ten times the last"), says = line();
    const X0 = 62, x = (t) => X0 + 66 * t, y = (v) => 286 - 20 * v;
    for (let t = 0; t <= 8; t += 2) S("line", { x1: x(t), x2: x(t), y1: 10, y2: 306, class: "axis" }, svg), word(svg, x(t), 330, t ? `10${"⁰¹²³⁴⁵⁶⁷⁸"[t]}` : "1", "lg-no");
    for (let v = 0; v <= 12; v += 3) S("line", { x1: X0, x2: x(8.6), y1: y(v), y2: y(v), class: "axis" }, svg), word(svg, 30, y(v) + 6, v ? `10${{ 3: "³", 6: "⁶", 9: "⁹", 12: "¹²" }[v]}` : "1", "lg-no");
    const curves = ["lg-a", "lg-b"].map((c) => S("path", { class: c }, svg)), now = S("line", { y1: 10, y2: 306, class: "lg-now" }, svg), dots = ["lg-a", "lg-b"].map((c) => S("circle", { r: 9, class: `${c} lg-dot` }, svg));
    const show = (v) => (Math.abs(v) >= 1e5 ? `${(v / 10 ** Math.floor(Math.log10(Math.abs(v)))).toFixed(1).replace(/\.0$/, "")} \\cdot 10^{${Math.floor(Math.log10(Math.abs(v)))}}` : `${+v.toPrecision(3)}`);
    const draw = () => {
      [a, b].forEach((k, i) => {
        let d = "";
        for (let t = 0; t <= 8.6; t += 0.02) {
          const v = X.runners[k].f(10 ** t);
          if (v > 0 && Math.log10(v) >= -1 && Math.log10(v) <= 13.8) d += `${d ? "L" : "M"}${x(t).toFixed(1)} ${y(Math.log10(v)).toFixed(1)}`;
        }
        curves[i].setAttribute("d", d);
        const v = X.runners[k].f(10 ** e), on = v > 0 && Math.log10(v) >= -1 && Math.log10(v) <= 13.8;
        dots[i].setAttribute("visibility", on ? "visible" : "hidden");
        if (on) dots[i].setAttribute("cx", x(e)), dots[i].setAttribute("cy", y(Math.log10(v)));
      });
      now.setAttribute("x1", x(e)), now.setAttribute("x2", x(e));
      const [s, from] = X.finally_(a, b), va = X.runners[a].f(10 ** e), vb = X.runners[b].f(10 ** e), A = `$${X.runners[a].tex}$`, B = `$${X.runners[b].tex}$`;
      const t = `At the time $x = ${show(10 ** e)}$ the first has $${show(va)}$ and the second $${show(vb)}$. `;
      says.innerHTML = inline(a === b ? "Both are the same." : t + (e >= from ? `**${s > 0 ? A : B} is ahead, and will be so for ever.**` : "This is not the end of the race."));
    };
    const keys = Object.keys(X.runners).map((k) => [k, `$${X.runners[k].tex}$`]);
    const one = choice(keys, a, (k) => ((a = k), draw())), two = choice(keys, b, (k) => ((b = k), draw()));
    one.classList.add("lg-first"), two.classList.add("lg-second");
    box.append(slider("Time", 0, 8.6, 0.02, e, (v) => ((e = v), draw())), says, one, two);
    draw();
  },

  creep(box) {
    let at = 0, steps = 0, whole = true, past = [], stuck = false;
    const svg = picture(box, "0 0 640 150", "A fence from 0 to 2, and how far one has come"), says = line();
    const x = (v) => 20 + 300 * v, near = (v) => Math.max(20, Math.min(620, 320 + (v - X.R2) * 2400));
    S("rect", { x: 20, y: 40, width: 600, height: 44, class: "lg-fence" }, svg);
    const done = S("rect", { x: 20, y: 40, height: 44, class: "lg-done" }, svg), promise = S("rect", { y: 40, height: 44, class: "lg-promise" }, svg), marks = group(svg), hole = S("line", { x1: x(X.R2), x2: x(X.R2), y1: 30, y2: 94, class: "lg-hole" }, svg), me = S("circle", { cy: 62, r: 10, class: "lg-me" }, svg);
    [0, 1, 2].forEach((v) => word(svg, x(v), 126, v, "lg-no"));
    const root = S("text", { x: x(X.R2), y: 126, class: "lg-no" }, svg);
    root.textContent = "√2";
    const r = () => X.reach(at);
    const step = () => {
      if (at >= 2) return;
      past.push(at);
      at = Math.min(2, at + r());
      steps++;
      stuck = false;
      draw();
    };
    const row = buttons([["As far as this point promises", step], ["Ten steps", () => { for (let i = 0; i < 10 && at < 2; i++) step(); }], ["Go to where the steps pile up", () => { if (at >= X.R2) return; whole ? ((past = []), (at = X.R2)) : (stuck = true); draw(); }], ["Begin again", () => ((at = steps = 0), (past = []), (stuck = false), draw())]]);
    const draw = () => {
      done.setAttribute("width", 300 * at);
      const far = at >= 2 ? 0 : r();
      promise.setAttribute("x", x(Math.max(0, at - far)));
      promise.setAttribute("width", Math.max(1, x(Math.min(2, at + far)) - x(Math.max(0, at - far))));
      me.setAttribute("cx", x(at));
      marks.replaceChildren();
      past.slice(-24).forEach((v) => S("line", { x1: x(v), x2: x(v), y1: 40, y2: 84, class: "lg-was" }, marks));
      hole.setAttribute("visibility", whole ? "hidden" : "visible");
      row.children[2].disabled = at >= X.R2 || steps < 5;
      row.children[0].disabled = row.children[1].disabled = at >= 2;
      const gap = X.R2 - at;
      says.innerHTML = inline(
        at >= 2 ? "**You have reached the end.** The whole fence has the colour of its beginning."
        : stuck ? "**There is no such place.** The steps pile up, but among the fractions there is no point where they do. Nobody is there who could promise anything."
        : at === X.R2 ? "You stand where the steps pile up. This point has its own promise. It reaches back to points that you have passed, and forward as well."
        : at > X.R2 ? `You are beyond the place where the steps piled up, at about $${num(at, 3)}$. The steps become longer again.`
        : steps === 0 ? "The point $0$ promises one colour as far as the bright stretch goes."
        : `${steps} ${steps === 1 ? "step" : "steps"}. You are at about $${num(at, 6)}$, and this point promises $${far < 1e-4 ? `${(far / 10 ** Math.floor(Math.log10(far))).toFixed(1)} \\cdot 10^{${Math.floor(Math.log10(far))}}` : num(far, 5)}$ to both sides.${gap < 0.02 ? " The steps pile up." : ""}`);
    };
    box.append(says, row, choice([[true, "All points"], [false, "Only fractions"]], true, (v) => ((whole = v), (at = steps = 0), (past = []), (stuck = false), draw())));
    draw();
  },

  closing(box) {
    let a = 0, b = [1, 1], mine = 0.35, round = 0, last = null;
    const svg = picture(box, "0 0 640 150", "The interval that is still free, enlarged to the whole width"), says = line();
    S("rect", { x: 40, y: 44, width: 560, height: 40, class: "lg-free" }, svg);
    S("line", { x1: 40, x2: 40, y1: 30, y2: 98, class: "lg-lena" }, svg);
    S("line", { x1: 600, x2: 600, y1: 30, y2: 98, class: "lg-rolf" }, svg);
    const left = S("text", { x: 40, y: 128, class: "lg-no lg-start" }, svg), right = S("text", { x: 600, y: 128, class: "lg-no lg-end" }, svg);
    const B = () => (b[0] / b[1]) * X.UNIT, value = () => Math.round(a + (B() - a) * mine);
    const small = () => B() - a < 4000;
    const me = grip(svg, { label: () => `Your number, ${(value() / X.UNIT).toFixed(6)}`, cls: "", step: 14, at: () => [40 + 560 * mine, 64], to: ([x]) => ((mine = Math.max(0.03, Math.min(0.97, (x - 40) / 560))), draw()) });
    const row = buttons([["Play this number", () => {
      if (small()) return;
      a = value();
      last = X.firstFree(a, b);
      b = last;
      round++;
      mine = 0.35;
      draw();
    }], ["Begin again", () => ((a = 0), (b = [1, 1]), (mine = 0.35), (round = 0), (last = null), draw())]]);
    const draw = () => {
      me.draw();
      left.textContent = round ? (a / X.UNIT).toFixed(7) : "0";
      right.textContent = plain(b);
      row.children[0].disabled = small();
      const list = X.listed(400), at = list.findIndex((f) => X.less([a, X.UNIT], f) && X.less(f, b));
      const first = list.slice(0, 7).map((f) => `$${tex(f)}$`).join(", ");
      says.innerHTML = inline(!round ? "Your number is the point that can be moved. Rolf will answer." : `Round ${round}. Rolf plays $${tex(last)}$. ${at < 0 ? "Of his list, more than the first four hundred fractions are out." : `Of his list ${first}, … the first $${at}$ ${at === 1 ? "is" : "are"} out.`}${small() ? " What is left is too short to be drawn here. The two can go on." : ` ${value() ? "" : ""}The next one that he would like to cross out is $${tex(X.firstFree(a, b))}$.`}`);
    };
    box.append(says, row);
    draw();
  },

  match(box) {
    let pairs = [], wrong = false;
    const MOST = 14, svg = picture(box, "0 0 640 330", "Two rows of numbers between 0 and 1, joined by lines"), says = line(), layer = group(svg);
    const F = X.listed(300), D = X.dyadics(300), v = ([p, q]) => p / q, x = (f) => 30 + 580 * v(f), rows = [92, 238];
    const who = () => {
      const side = pairs.length % 2;
      return [side, (side ? D : F).find((f) => !pairs.some((p) => v(p[side]) === v(f)))];
    };
    const place = (i) => {
      const [side, m] = who(), o = 1 - side, right = pairs.filter((p) => v(p[side]) < v(m)).length;
      wrong = i !== right;
      if (!wrong) {
        const lo = i ? pairs[i - 1][o] : [0, 1], hi = i < pairs.length ? pairs[i][o] : [1, 1], pair = [];
        pair[side] = m;
        pair[o] = side ? X.between(lo, hi) : X.dyadic(v(lo), v(hi));
        pairs.splice(i, 0, pair);
      }
      draw(true);
    };
    const draw = (keep) => {
      const had = keep && focused(box)?.closest?.("svg");
      layer.replaceChildren();
      for (const [i, y] of rows.entries()) S("line", { x1: 30, x2: 610, y1: y, y2: y, class: "lg-line" }, layer), word(layer, 30, i ? 312 : 26, i ? "Only halves of halves" : "All fractions", "lg-side");
      pairs.forEach((p) => S("line", { x1: x(p[0]), y1: rows[0], x2: x(p[1]), y2: rows[1], class: "lg-pair" }, layer));
      pairs.forEach((p) => p.forEach((f, i) => S("circle", { cx: x(f), cy: rows[i], r: 6, class: "lg-point" }, layer)));
      if (pairs.length < MOST) {
        const [side, m] = who(), o = 1 - side;
        S("path", { d: `M${x(m)} ${rows[side] + (side ? 12 : -12)}l-9 ${side ? 16 : -16}h18z`, class: "lg-mark" }, layer);
        S("circle", { cx: x(m), cy: rows[side], r: 8, class: "lg-me" }, layer);
        const ends = [30, ...pairs.map((p) => x(p[o])), 610];
        for (let i = 0; i + 1 < ends.length; i++) {
          const g = group(layer), w = ends[i + 1] - ends[i];
          S("rect", { x: ends[i] + Math.min(3, w / 6), y: rows[o] - 24, width: Math.max(1, w - Math.min(6, w / 3)), height: 48, class: "lg-gap" }, g);
          press(g, `Gap ${i + 1} of ${ends.length - 1}`, () => place(i));
        }
        if (had) layer.querySelector(".press")?.focus({ preventScroll: true });
        says.innerHTML = inline(`${wrong ? "**There the lines would cross.** " : ""}${pairs.length ? `${pairs.length} ${pairs.length === 1 ? "pair" : "pairs"}. ` : ""}$${tex(m)}$ ${side ? "from below" : "from above"} has no partner yet. Press a gap in the row ${side ? "above" : "below"}.`);
      } else says.innerHTML = inline(`**${MOST} pairs, and no line crosses another.** There was always room, and there always will be.`);
    };
    box.append(says, buttons([["Begin again", () => ((pairs = []), (wrong = false), draw())]]));
    draw();
  },

  wishes(box) {
    let ks = [];
    const MOST = 9, svg = picture(box, "0 0 640 170", "The part where all wishes so far are granted, enlarged, with the places where the next wish is granted"), says = line(), layer = group(svg);
    const ends = () => {
      const n = ks.length, k = ks.at(-1);
      return n ? [(k + 0.25) / 5 ** n, (k + 0.75) / 5 ** n] : [0, 1];
    };
    const draw = () => {
      layer.replaceChildren();
      const [lo, hi] = ends(), n = ks.length, x = (v) => 20 + (600 * (v - lo)) / (hi - lo), m = 5 ** (n + 1);
      S("rect", { x: 20, y: 40, width: 600, height: 60, class: "lg-fence" }, layer);
      for (let j = Math.ceil(m * lo - 1e-6); j <= m * hi + 1e-6; j++) {
        const at = x(j / m);
        S("line", { x1: at, x2: at, y1: 28, y2: 112, class: "lg-was" }, layer);
        word(layer, Math.max(24, Math.min(616, at)), 142, n < 3 ? j : "", "lg-no");
      }
      if (n < MOST) X.next(ks.at(-1) ?? null).forEach((j, i) => {
        const g = group(layer), p = x((j + 0.25) / m), q = x((j + 0.75) / m);
        S("rect", { x: p, y: 40, width: q - p, height: 60, class: "lg-good" }, g);
        press(g, `Stretch ${i + 1}`, () => {
          const had = focused(box)?.closest?.("svg");
          ks.push(j);
          draw();
          if (had) layer.querySelector(".press")?.focus({ preventScroll: true });
        });
      });
      const mid = ((lo + hi) / 2).toFixed(Math.min(9, n + 3));
      says.innerHTML = inline(n === MOST ? `**Nine wishes are granted**, by all numbers of this stretch, for instance by $${mid}$. There is room for the next one, but not on this screen.` : n ? `Here ${n === 1 ? "the first wish is" : `the first $${n}$ wishes are`} granted, for instance by $${mid}$. The lines are the places where $${m}x$ is a whole number. In the marked stretches it stays $\\frac14$ away from them.` : "The numbers from $0$ to $1$. The lines are the places where $5x$ is a whole number. In the marked stretches it is at least $\\frac14$ away.");
      back.children[0].disabled = !n;
    };
    const back = buttons([["One wish back", () => (ks.pop(), draw())], ["Begin again", () => ((ks = []), draw())]]);
    box.append(says, back);
    draw();
  },

  waiting(box) {
    let steps = 0;
    const list = el('<ol class="lg-programs"></ol>'), says = line();
    const draw = () => {
      const on = X.running(steps);
      list.innerHTML = X.programs.map(([t, n], i) => `<li class="${on[i] ? "" : "lg-stopped"}"><span>${inline(`Look for ${t}.`)}</span><b>${on[i] ? "running" : inline(`stopped, $+\\frac1{${2 ** (i + 1)}}$`)}</b></li>`).join("");
      const s = X.total(steps), p = s * 256;
      let q = 256, r = p;
      while (r && r % 2 === 0) (r /= 2), (q /= 2);
      const still = on.filter(Boolean).length;
      says.innerHTML = inline(steps ? `After $${steps}$ steps of each: the sum is $${p ? `\\frac{${r}}{${q}} = ${s}` : 0}$, and ${still} programs are still running. ${steps >= 1e4 ? "Will they ever stop? The sum does not say that it is finished." : ""}` : "Nothing has been run yet. The sum is $0$.");
    };
    box.append(choice([[0, "Not yet"], [10, "$10$ steps"], [100, "$100$ steps"], [1000, "$1000$ steps"], [10000, "$10\\,000$ steps"], [20000, "$20\\,000$ steps"]], 0, (n) => ((steps = n), draw())), says, list);
    draw();
  },
};
