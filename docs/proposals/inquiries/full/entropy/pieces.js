// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const text = (parent, x, y, cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
const short = (x, d = 3) => String(+x.toFixed(d));

export const pieces = {
  guess(box) {
    const ABC = [..."ABCDEFGHIJKLMNOPQRSTUVWXYZ", " "];
    let which = 0, at, tries, counts, bare;
    const row = el('<div class="secret" role="img"></div>'), says = line(), keys = el('<div class="keys" role="group" aria-label="Letters"></div>');
    const read = (c) => (c === " " ? "gap" : c);
    const byKey = ABC.map((c) => {
      const b = el(`<button type="button">${read(c)}</button>`);
      b.addEventListener("click", () => tell(c));
      keys.append(b);
      return b;
    });
    const said = () => X.sentences[which];
    const tell = (c) => {
      if (at >= said().length || tries.includes(c)) return;
      tries.push(c);
      if (c === said()[at]) (counts.push(tries.length), at++, (tries = []));
      draw();
    };
    const draw = () => {
      const s = said(), done = at === s.length;
      row.replaceChildren(...[...s].map((c, i) => el(`<span class="${i === at ? "now" : i < at && counts[i] === 1 ? "easy" : ""}"><b>${i >= at ? "·" : bare ? "&nbsp;" : c === " " ? "␣" : c}</b><i>${i < at ? counts[i] : "&nbsp;"}</i></span>`)));
      row.setAttribute("aria-label", bare ? `The numbers ${counts.join(" ")}` : `Known so far: ${s.slice(0, at) || "nothing"}`);
      byKey.forEach((b, i) => b.setAttribute("aria-disabled", done || tries.includes(ABC[i])));
      rub.firstChild.disabled = !done;
      rub.firstChild.textContent = bare ? "Show the letters" : "Rub out the letters";
      const first = counts.filter((n) => n === 1).length;
      says.textContent = done ? `Of ${s.length} letters and gaps, ${first} were right at the first guess.` : tries.length ? `Not ${tries.map(read).join(", ")}. Guess again.` : at ? `Yes, after ${many(counts[at - 1], "guess", "guesses")}. And the next one?` : "What does the sentence begin with?";
    };
    const start = () => ((at = 0), (tries = []), (counts = []), (bare = false), draw());
    const rub = buttons([["Rub out the letters", () => ((bare = !bare), draw())]]);
    rub.append(...buttons([["Another sentence", () => ((which = (which + 1) % X.sentences.length), start())]]).children);
    box.addEventListener("keydown", (e) => {
      const c = e.key.toUpperCase();
      if (c.length === 1 && c >= "A" && c <= "Z" && !e.ctrlKey && !e.metaKey && !e.altKey) tell(c);
    });
    box.append(row, says, keys, rub);
    start();
  },

  room(box) {
    let taken = ["0"], note = "";
    const svg = picture(box, "0 0 640 262", "Words of zeros and ones. Under each word stand those that begin with it.");
    svg.removeAttribute("role");
    const cells = [];
    for (let l = 1; l <= 4; l++)
      for (let k = 0; k < 2 ** l; k++) {
        const w = k.toString(2).padStart(l, "0"), wide = 640 / 2 ** l, x = k * wide, y = (l - 1) * 65;
        const g = group(svg);
        S("rect", { x: x + 2, y: y + 2, width: wide - 4, height: 61, class: "word" }, g);
        const t = S("text", { x: x + wide / 2, y: y + 41, class: "word__n", ...(l === 4 && { transform: `rotate(-90 ${x + wide / 2} ${y + 33})` }) }, g);
        t.textContent = w;
        press(g, `Word ${w}`, () => {
          const other = taken.find((v) => v !== w && X.near(v, w));
          note = "";
          if (taken.includes(w)) taken = taken.filter((v) => v !== w);
          else if (other) note = other.length < w.length ? `${w} begins with ${other}, and that is taken. ` : `${w} is the beginning of ${other}, and that is taken. `;
          else taken.push(w);
          draw();
        });
        cells.push([g, w]);
      }
    const says = line();
    const draw = () => {
      for (const [g, w] of cells) {
        const own = taken.includes(w), gone = !own && taken.some((v) => X.near(v, w));
        g.setAttribute("class", `press${own ? " own" : gone ? " gone" : ""}`);
        g.setAttribute("aria-pressed", own);
      }
      const list = [...taken].sort((a, b) => a.length - b.length || (a < b ? -1 : 1));
      says.textContent = note || (list.length ? `Taken: ${list.join(", ")}. Lengths ${list.map((w) => w.length).join(", ")}. They take ${short(X.room(list.map((w) => w.length)), 4)} of the width.` : "Nothing is taken.");
    };
    box.append(says, buttons([["Take nothing", () => ((taken = []), (note = ""), draw())]]));
    draw();
  },

  horses(box) {
    const { p, say, from } = X.races.horses, W = 440;
    let len = p.map(() => from);
    const svg = picture(box, "0 0 640 210", "Above, the line cut by the chances. Below, the line cut by the room of the words."), says = line();
    const row = el('<div class="lengths"></div>');
    const outs = p.map((_, i) => {
      const cell = el(`<div role="group" aria-label="Horse ${i + 1}, chance ${say[i]}"><span>${say[i]}</span></div>`), out = el("<b></b>");
      const step = (d, sign, name) => {
        const b = el(`<button type="button" aria-label="${name}">${sign}</button>`);
        b.addEventListener("click", () => ((len[i] = Math.min(8, Math.max(1, len[i] + d))), draw()));
        return b;
      };
      cell.append(step(-1, "−", "Shorter word"), out, step(1, "+", "Longer word"));
      row.append(cell);
      return out;
    });
    const draw = () => {
      svg.replaceChildren();
      const used = X.room(len);
      let a = 0, b = 0;
      p.forEach((x, i) => {
        const q = 2 ** -len[i], [u, v] = [Math.min(640, b * W), Math.min(640, (b + q) * W)];
        S("polygon", { points: `${a * W},60 ${(a + x) * W},60 ${v},130 ${u},130`, class: `band band--${i % 2}` }, svg);
        S("rect", { x: a * W, y: 20, width: x * W, height: 40, class: "cut" }, svg);
        S("rect", { x: u, y: 130, width: v - u, height: 40, class: "cut cut--room" }, svg);
        a += x;
        b += q;
        outs[i].textContent = len[i];
      });
      S("line", { x1: W, y1: 8, x2: W, y2: 182, class: "end" }, svg);
      text(svg, 0, 14, "small", "chances");
      text(svg, 0, 190, "small", "room of the words");
      const mean = X.average(p, len);
      says.textContent = used > 1 ? `The words need ${short(used)} of the room. That is too much, there is no such list.` : `The words take ${short(used)} of the room. A message has ${short(mean)} bits on average.`;
      svg.classList.toggle("over", used > 1);
    };
    box.append(says, row, buttons([["All with three bits", () => ((len = p.map(() => from)), draw())]]));
    draw();
  },

  join(box) {
    const lists = { ten: [4, 3, 2, 1], twenty: [8, 5, 3, 2, 1, 1] };
    let name = "ten", trees, picked, sums;
    const svg = picture(box, "0 0 640 400", "Weights that are joined in pairs");
    svg.removeAttribute("role");
    const says = line();
    const start = () => ((trees = lists[name].map((w) => ({ w, up: 0 }))), (picked = null), (sums = []), draw());
    const leaves = (t) => (t.a ? [...leaves(t.a), ...leaves(t.b)] : [t]);
    const draw = () => {
      svg.replaceChildren();
      const all = trees.flatMap(leaves), gap = 640 / all.length;
      const place = (t) => {
        if (t.a) (place(t.a), place(t.b), (t.x = (t.a.x + t.b.x) / 2));
        else t.x = (all.indexOf(t) + 0.5) * gap;
        t.y = 365 - t.up * 66;
      };
      const show = (t, root) => {
        for (const c of t.a ? [t.a, t.b] : []) (S("line", { x1: t.x, y1: t.y, x2: c.x, y2: c.y, class: "branch" }, svg), show(c, false));
        const g = group(svg, { class: root ? (t === picked ? "weight now" : "weight") : "weight inner" });
        S("circle", { cx: t.x, cy: t.y, r: 27 }, g);
        text(g, t.x, t.y + 8, "weight__n", t.w);
        if (root && trees.length > 1) press(g, `Weight ${t.w}`, () => {
          if (!picked) picked = t;
          else if (picked === t) picked = null;
          else {
            const both = { a: picked, b: t, w: picked.w + t.w, up: Math.max(picked.up, t.up) + 1 };
            trees = trees.map((x) => (x === picked ? both : x)).filter((x) => x !== t);
            sums.push(both.w);
            picked = null;
          }
          draw();
        });
      };
      trees.forEach(place);
      trees.forEach((t) => show(t, true));
      const n = X.sum(lists[name]), s = X.sum(sums), best = X.huffman(lists[name]);
      says.textContent = !sums.length ? (picked ? "And with which one?" : `${n} cards in ${lists[name].length} kinds. Join two weights.`) : `Joined so far: ${sums.join(" + ")}${sums.length > 1 ? ` = ${s}` : ""}.${trees.length > 1 ? "" : ` That is ${short(s / n)} questions on average. ${s === best ? "No plan needs fewer." : "There is a better plan."}`}`;
    };
    box.append(says, choice([["ten", "Ten cards"], ["twenty", "Twenty cards"]], name, (v) => ((name = v), start())), buttons([["Begin again", start]]));
    start();
  },

  line(box) {
    let row = "";
    const svg = picture(box, "0 0 640 236", "The line from 0 to 1, and the part that belongs to the row, magnified"), says = line(), out = el('<p class="row"></p>');
    const full = () => X.lg(1 / X.part(row)[1]) > 28 || row.length >= 60;
    const add = (x) => (full() || (row += x), draw());
    const draw = () => {
      const [a, w] = X.part(row), x = a * 640, u = Math.max(3, w * 640), left = Math.min(x, 637);
      svg.replaceChildren();
      S("rect", { x: 1, y: 24, width: 638, height: 36, class: "whole" }, svg);
      S("rect", { x: left, y: 24, width: u, height: 36, class: "mine" }, svg);
      S("path", { d: `M${left} 60L1 130H639L${left + u} 60Z`, class: "beam" }, svg);
      S("rect", { x: 1, y: 130, width: 574, height: 56, class: "heads" }, svg);
      S("rect", { x: 575, y: 130, width: 64, height: 56, class: "tails" }, svg);
      text(svg, 288, 165, "onhead", "heads");
      text(svg, 607, 165, "ontail", "tails");
      text(svg, 1, 16, "small", "0");
      text(svg, 630, 16, "small", "1");
      text(svg, 1, 208, "small", row ? "the part of your row, magnified" : "the whole line");
      const word = X.word([a, w]);
      out.textContent = row ? row.replace(/h/g, "H").replace(/t/g, "T") : "no toss yet";
      says.textContent = row ? `The chance of this row is ${w > 1e-3 ? short(w, 4) : w.toExponential(1).replace("e-", " · 10⁻").replace(/⁻(\d+)/, (_, d) => "⁻" + [...d].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]).join(""))}. ${many(row.length, "toss", "tosses")}, ${word.length ? `and the word ${word} with ${many(word.length, "bit")} is enough` : "and they need no bit yet"}.${full() ? " The page can draw no finer." : ""}` : "Each toss chooses one of the two parts, and the next toss cuts that part.";
    };
    const toss = (n) => {
      for (let i = 0; i < n && !full(); i++) row += Math.random() < 0.9 ? "h" : "t";
      draw();
    };
    box.append(out, says, buttons([["Heads", () => add("h")], ["Tails", () => add("t")], ["Toss the bent coin", () => toss(1)], ["Toss ten times", () => toss(10)], ["Back one", () => ((row = row.slice(0, -1)), draw())], ["Begin again", () => ((row = ""), draw())]]));
    draw();
  },

  budget(box) {
    let n = 10, r = 0.6;
    const svg = picture(box, "0 0 640 330", "The chance to have a name, for each number of bits"), says = line();
    const at = (x, y) => [50 + x * 570, 290 - y * 260];
    for (const y of [0, 0.5, 1]) (S("line", { x1: 50, x2: 620, y1: at(0, y)[1], y2: at(0, y)[1], class: "axis" }, svg), text(svg, 4, at(0, y)[1] + 5, "small", `${y * 100} %`));
    for (const x of [0, 0.25, 0.5, 0.75, 1]) text(svg, at(x, 0)[0] - 10, 312, "small", x);
    const curves = [10, 100, 1000].map((m) => {
      const pts = Array.from({ length: 201 }, (_, i) => at(i / 200, X.named(m, (m * i) / 200)).join());
      return [m, S("polyline", { points: pts.join(" ") }, svg)];
    });
    const stem = S("line", { class: "stem", y2: 290 }, svg), dot = S("circle", { r: 9, class: "spot" }, svg);
    const draw = () => {
      const c = X.named(n, n * r), [x, y] = at(r, c);
      curves.forEach(([m, e]) => e.setAttribute("class", m === n ? "curve" : "thin"));
      for (const [k, v] of Object.entries({ x1: x, x2: x, y1: y })) stem.setAttribute(k, v);
      dot.setAttribute("cx", x);
      dot.setAttribute("cy", y);
      const pc = c * 100;
      says.innerHTML = inline(`${short(r, 2)} bits for each of ${n} tosses: $2^{${short(n * r, 1)}}$ rows have a name. The row that comes has one with the chance ${pc > 99.95 ? "over 99.9" : pc < 0.05 ? "under 0.1" : pc.toFixed(1)} %.`);
    };
    box.append(says, choice([[10, "Ten tosses"], [100, "A hundred"], [1000, "A thousand"]], n, (v) => ((n = v), draw())), slider("Bits for each toss", 0, 1, 0.01, r, (v) => ((r = v), draw())));
    draw();
  },

  bets(box) {
    const p = X.field, name = ["First, 1/2", "Second, 1/4", "Third, 1/8", "Fourth, 1/8"];
    let parts = [10, 0, 0, 0], mine, other, wins;
    const svg = picture(box, "0 0 640 300", "The money of two players after each race, on a scale of powers of ten"), says = line(), share = el('<p class="quiet"></p>');
    const split = () => parts.map((x) => x / (X.sum(parts) || 1));
    const run = (k) => {
      const q = split();
      if (!X.sum(parts)) return draw();
      for (let i = 0; i < k && mine.length < 2001; i++) {
        const w = X.winner(p);
        wins[w]++;
        mine.push(mine[mine.length - 1] + X.lg(4 * q[w]));
        other.push(other[other.length - 1] + X.lg(4 * p[w]));
      }
      draw();
    };
    const coins = (l) => {
      const v = l * Math.log10(2) + 2;
      return v === -Infinity ? "nothing" : v < 0 ? "less than one coin" : v < 6 ? `${Math.floor(10 ** v + 1e-6).toLocaleString("en")} coins` : `about $10^{${Math.round(v)}}$ coins`;
    };
    const draw = () => {
      const n = mine.length - 1, ten = (l) => l * Math.log10(2), wide = Math.max(20, n), seen = [...mine, ...other].filter(Number.isFinite).map(ten);
      const lo = Math.min(-2, Math.floor(Math.min(...seen))), hi = Math.max(2, Math.ceil(Math.max(...seen)));
      const pt = (i, l) => [(i / wide) * 640, l === -Infinity ? 300 : 290 - ((ten(l) - lo) / (hi - lo)) * 280];
      svg.replaceChildren();
      const every = Math.max(1, Math.ceil((hi - lo) / 12));
      for (let y = lo; y <= hi; y++) if (y === 0 || (y - lo) % every === 0) S("line", { x1: 0, x2: 640, y1: pt(0, y / Math.log10(2))[1], y2: pt(0, y / Math.log10(2))[1], class: y ? "axis" : "axis zero" }, svg);
      const way = (list, cls) => {
        const end = list.indexOf(-Infinity), cut = end < 0 ? list : list.slice(0, end + 1);
        S("polyline", { points: cut.map((l, i) => pt(i, l).join()).join(" "), class: cls }, svg);
      };
      way(other, "rival");
      way(mine, "money");
      const q = split();
      share.textContent = X.sum(parts) ? `Shares: ${q.map((x) => `${Math.round(x * 100)} %`).join(", ")}` : "Put something on a horse.";
      says.innerHTML = inline(n ? `After ${many(n, "race")}, won by the four horses ${wins.join(", ")} times: you have ${coins(mine[n])}, and the other player has ${coins(other[n])}.` : "You both begin with 100 coins, at the thick line. From a coin to ten coins it is as far up as from ten to a hundred.");
    };
    const start = () => ((mine = [0]), (other = [0]), (wins = [0, 0, 0, 0]), draw());
    const set = el('<div class="stakes"></div>');
    name.forEach((t, i) => set.append(slider(t, 0, 10, 1, parts[i], (v) => ((parts[i] = v), draw()))));
    box.append(says, set, share, buttons([["One race", () => run(1)], ["A hundred races", () => run(100)], ["Begin again", start]]));
    start();
  },

  mind(box) {
    let page, row, right, bits;
    const says = line(), strip = el('<div class="strip" aria-hidden="true"></div>');
    const svg = picture(box, "0 0 640 280", "How many bits the page needs, against the number of presses");
    const tell = (x) => {
      const h = page.heads(), guess = h > 0.5 ? "h" : h < 0.5 ? "t" : "";
      if (guess === x) right++;
      page.press(x);
      row.push([x, guess === x]);
      bits.push(page.bits());
    };
    const draw = () => {
      const n = row.length, wide = Math.max(60, n), high = Math.max(wide, ...bits) * 1.05, pt = (i, b) => `${40 + (i / wide) * 590},${250 - (b / high) * 235}`;
      svg.replaceChildren();
      S("line", { x1: 40, y1: 250, x2: 630, y2: 250, class: "axis" }, svg);
      S("polyline", { points: `${pt(0, 0)} ${pt(wide, wide)}`, class: "rival" }, svg);
      S("polyline", { points: bits.map((b, i) => pt(i, b)).join(" "), class: "money" }, svg);
      text(svg, 40, 272, "small", "presses");
      text(svg, 545, 272, "small", `${wide}`);
      text(svg, 40, 14, "small", "grey: one bit for each press");
      strip.replaceChildren(...Array.from({ length: 30 }, (_, i) => row[Math.max(0, n - 30) + i]).map((r) => el(`<i class="${r ? `${r[0]}${r[1] ? " hit" : ""}` : ""}">${r ? r[0].toUpperCase() : ""}</i>`)));
      says.textContent = n ? `${many(n, "press", "presses")}. The page needed ${bits[n].toFixed(1)} bits. It had the likelier side right ${many(right, "time")}.` : "Heads or tails? A gold square will mean: the page held this side for the likelier one.";
    };
    const start = () => ((page = X.learner()), (row = []), (right = 0), (bits = [0]), draw());
    const coin = () => {
      for (let i = 0; i < 100; i++) tell(Math.random() < 0.5 ? "h" : "t");
      draw();
    };
    box.prepend(strip);
    const both = buttons([["Heads", () => (tell("h"), draw())], ["Tails", () => (tell("t"), draw())]]);
    both.classList.add("two");
    box.append(both, says, buttons([["Begin again", start], ["Let a fair coin press 100 times", coin]]));
    start();
  },

  boxes(box) {
    const N = 15;
    let mine = Array.from({ length: N }, (_, i) => [2, 5, 6, 11, 12].includes(i + 1)), odd = 8;
    const four = (x) => x.toString(2).padStart(4, "0");
    const says = line();
    const list = (title, act) => {
      const row = el(`<div class="ticks" role="group" aria-label="${title}"></div>`);
      const all = mine.map((_, i) => {
        const b = el(`<button type="button">${i + 1}</button>`);
        b.addEventListener("click", () => (act(i), draw()));
        row.append(b);
        return b;
      });
      box.append(el(`<p class="ticks__of">${title}</p>`), row);
      return all;
    };
    const up = list("My list", (i) => (mine[i] = !mine[i])), low = list("Your list", (i) => (odd = odd === i ? -1 : i));
    const draw = () => {
      const yours = mine.map((x, i) => (i === odd ? !x : x));
      up.forEach((b, i) => b.setAttribute("aria-pressed", mine[i]));
      low.forEach((b, i) => b.setAttribute("aria-pressed", yours[i]));
      says.innerHTML = `I send <b class="bits">${four(X.add(mine))}</b>. The same rule, used on your list, gives <b class="bits">${four(X.add(yours))}</b>.`;
    };
    box.append(says, el('<p class="quiet">Press a box of your list to make it differ there, and once more to make the lists equal.</p>'));
    draw();
  },

  shadows(box) {
    const N = 4, key = (x, y, z) => [x, y, z].join();
    let cells = new Set([key(0, 0, 0), key(0, 0, 1), key(1, 0, 0), key(2, 2, 0)]);
    const svg = picture(box, "-250 -250 500 480", "Cubes in the corner of a room, with their shadows on the floor and on two walls"), side = el("<div></div>"), says = line();
    const at = (x, y, z) => `${(x - y) * 52},${(x + y) * 28 - z * 54}`;
    const face = (pts, cls) => S("polygon", { points: pts.map((q) => at(...q)).join(" "), class: cls }, svg);
    const floors = el('<div class="floors"></div>'), cellsAt = [];
    for (let z = 0; z < N; z++) {
      const f = el(`<div role="group" aria-label="Floor ${z + 1}"><p>${["Lowest floor", "Second floor", "Third floor", "Top floor"][z]}</p></div>`), g = el('<div class="grid"></div>');
      for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
        const b = el(`<button type="button" aria-label="Row ${y + 1}, place ${x + 1}"></button>`), k = key(x, y, z);
        b.addEventListener("click", () => (cells.delete(k) || cells.add(k), draw()));
        cellsAt.push([b, k]);
        g.append(b);
      }
      f.append(g);
      floors.append(f);
    }
    const draw = () => {
      svg.replaceChildren();
      const [floor, front, left] = X.shadows([...cells]);
      for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) {
        const k = `${i},${j}`;
        face([[i, j, 0], [i + 1, j, 0], [i + 1, j + 1, 0], [i, j + 1, 0]], floor.has(k) ? "wall dark" : "wall");
        face([[i, 0, j], [i + 1, 0, j], [i + 1, 0, j + 1], [i, 0, j + 1]], front.has(k) ? "wall dark" : "wall");
        face([[0, i, j], [0, i + 1, j], [0, i + 1, j + 1], [0, i, j + 1]], left.has(k) ? "wall dark" : "wall");
      }
      const far = [...cells].map((k) => k.split(",").map(Number)).sort((a, b) => X.sum(a) - X.sum(b));
      for (const [x, y, z] of far) {
        const [u, v, w] = [x + 1, y + 1, z + 1];
        face([[x, y, w], [u, y, w], [u, v, w], [x, v, w]], "cube cube--top");
        face([[x, v, z], [u, v, z], [u, v, w], [x, v, w]], "cube cube--left");
        face([[u, y, z], [u, v, z], [u, v, w], [u, y, w]], "cube cube--right");
      }
      cellsAt.forEach(([b, k]) => b.setAttribute("aria-pressed", cells.has(k)));
      const [a, b, c] = [floor.size, front.size, left.size];
      says.innerHTML = inline(`${many(cells.size, "cube")}. Shadows ${a} on the floor, ${b} and ${c} on the walls. $${a} \\cdot ${b} \\cdot ${c} = ${a * b * c}$, and $${cells.size}^2 = ${cells.size ** 2}$.`);
    };
    const brick = () => {
      cells = new Set();
      for (let x = 0; x < 2; x++) for (let y = 0; y < 3; y++) for (let z = 0; z < 4; z++) cells.add(key(x, y, z));
      draw();
    };
    side.append(floors, says, buttons([["A brick 2, 3, 4", brick], ["Empty the room", () => (cells.clear(), draw())]]));
    box.append(side);
    draw();
  },
};
