// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const { upto } = X;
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
const named = (m) => `${+m[0] + 1}${+m[1] + 1}`;
const spelt = (d) => `$${d.split(" ").map(named).join(" \\mid ")}$`;

export const pieces = {
  days(box) {
    let list = [], first = null, note = "";
    const found = new Set(), svg = used(box, "0 0 640 330", "Six teams in a circle, and five days"), says = line(), tally = el('<p class="quiet tally"></p>');
    const at = (i) => [160 + 118 * Math.sin((Math.PI * i) / 3), 165 - 118 * Math.cos((Math.PI * i) / 3)];
    const taken = () => list.slice(0, 3 * Math.floor(list.length / 3));
    const today = () => (list.length === 15 ? [] : list.slice(3 * Math.floor(list.length / 3)));
        // the last day with a match, full or not: its matches can be taken away again
    const lastDay = () => 3 * Math.floor((list.length - 1) / 3);
    const play = (x, y) => {
      const m = X.match(x, y), k = list.indexOf(m);
      note = "";
      if (k >= 0 && k >= lastDay()) list.splice(k, 1);
      else if (list.includes(m)) note = `The match $${named(m)}$ has taken place already, on an earlier day.`;
      else if (list.length < 15) {
        const busy = today().join("");
        if (busy.includes(x) || busy.includes(y)) note = "Each team plays only once a day.";
        else list.push(m);
      }
      if (list.length === 15) found.add(upto(5).map((d) => list.slice(3 * d, 3 * d + 3).sort().join(" ")).sort().join());
    };
    const draw = () => {
      svg.replaceChildren();
      const past = taken(), now = today(), lines = (l, cls) => l.forEach((m) => S("line", { x1: at(+m[0])[0], y1: at(+m[0])[1], x2: at(+m[1])[0], y2: at(+m[1])[1], class: cls }, svg));
      lines(past, "match"), lines(now, "match match--now");
      upto(6).forEach((i) => {
        const [cx, cy] = at(i), g = group(svg, { class: `team${first === i ? " team--on" : ""}` });
        S("circle", { cx, cy, r: 27, class: "disc" }, g);
        label(g, cx, cy + 7, i + 1);
        press(g, `Team ${i + 1}`, () => {
          if (first === null) first = i;
          else {
            if (first !== i) play(first, i);
            first = null;
          }
          draw();
        });
      });
      upto(5).forEach((d) => {
        label(svg, 365, 55 + 58 * d, `Day ${d + 1}`, "small");
        upto(3).forEach((k) => {
          const m = list[3 * d + k];
          S("rect", { x: 405 + 76 * k, y: 28 + 58 * d, width: 68, height: 42, rx: 6, class: `slot ${m ? "slot--full" : ""}` }, svg);
          if (m) label(svg, 439 + 76 * k, 56 + 58 * d, `${+m[0] + 1} – ${+m[1] + 1}`);
        });
      });
      const rest = X.DAYS.filter((d) => now.every((m) => d.includes(m)) && !d.split(" ").some((m) => past.includes(m)));
      const state = list.length === 15 ? "A complete schedule!" : rest.length ? `Day $${Math.floor(list.length / 3) + 1}$.` : "This cannot be completed: every day that is still possible repeats a match.";
      say(says, `${note || state}`);
      say(tally, `Schedules found: $${found.size}$.`);
    };
    box.append(says, tally, buttons([["Take the last match away", () => (list.pop(), (note = ""), draw())], ["Empty the plan", () => ((list = []), (first = null), (note = ""), draw())]]));
    draw();
  },

  cards(box) {
    let pack = upto(12), times = 0;
    const svg = picture(box, "0 0 640 190", "Twelve cards in two rows, opposite cards one above the other"), says = line(), days = el('<div class="lines"></div>');
    const draw = () => {
      svg.replaceChildren();
      upto(6).forEach((i) => {
        label(svg, 80 + 96 * i, 18, i + 1, "small quiet-tag");
        [[pack[i], 28], [pack[11 - i], 108]].forEach(([c, y]) => {
          const pair = Math.min(c, 11 - c);
          S("rect", { x: 48 + 96 * i, y, width: 64, height: 72, rx: 7, class: `card card--${pair}` }, svg);
          label(svg, 80 + 96 * i, y + 45, c + 1, "tag big");
        });
      });
      const who = upto(6).map((i) => Math.min(pack[i], 11 - pack[i]));
      say(says, `${times ? `$${times}$ ${times === 1 ? "shuffle" : "shuffles"}.` : "The pack is new."} Above are the first six cards, below the last six, from right to left. Each couple has its colour.`);
      days.innerHTML = X.KEPT.map((d) => `<p>${inline(`Places ${spelt(d)}, couples ${spelt(X.moveDay(who, d))}`)}</p>`).join("");
    };
    const go = (g) => () => ((pack = X.shuffled(pack, g)), times++, draw());
    box.append(says, days, buttons([["The top card stays on top", go(X.topStays(6))], ["It becomes the second", go(X.topSecond(6))], ["A new pack", () => ((pack = upto(12)), (times = 0), draw())]]));
    draw();
  },

  vote(box) {
    let m = 3, n = 3;
    const seen = new Map(), svg = picture(box, "0 0 640 215", "The lists of the voters"), says = line(), tally = el('<p class="quiet tally"></p>'), L = "abcdef";
    const draw = () => {
      svg.replaceChildren();
      const sum = X.asSum(m, n);
      seen.set(`${m},${n}`, !sum);
      if (sum) {
        const { z, lists } = X.undecided(sum, n), w = Math.min(60, 620 / n);
        lists.forEach((l, i) => {
          S("rect", { x: 10 + w * i, y: 8, width: w - 6, height: 28 * m + 14, rx: 5, class: "slot" }, svg);
          l.forEach((p, k) => label(svg, 10 + w * i + (w - 6) / 2, 34 + 28 * k, L[p], `tag ballot--${sum.findIndex((_, j) => p < sum.slice(0, j + 1).reduce((a, b) => a + b, 0))}`));
        });
        const turn = [...new Set(z)].length ? sum.map((d, j) => {
          const o = sum.slice(0, j).reduce((a, b) => a + b, 0);
          return [...upto(d), 0].map((i) => L[o + i]).join(" \\to ");
        }) : [];
        say(says, `No fair rule: $${m} = ${sum.join(" + ")}$. Rename ${turn.map((t) => `$${t}$`).join(" and ")}: the lists are the same as a whole, and every name has changed.`);
      } else {
        label(svg, 320, 100, "There is a fair rule.", "tag big");
        const d = upto(n).map((i) => i + 1).filter((x) => x > 1 && n % x === 0);
        say(says, `${d.length ? `The divisors of $${n}$ larger than $1$: ${d.map((x) => `$${x}$`).join(", ")}.` : "$1$ has no divisor larger than $1$."} $${m}$ is not a sum of them.`);
      }
      const good = upto(12).map((i) => i + 1).filter((k) => seen.get(`${m},${k}`));
      say(tally, `Fair rules found for $${m}$ proposals, with this many voters: ${good.map((k) => `$${k}$`).join(", ") || "none so far"}.`);
    };
    box.append(says, tally, slider("Proposals", 2, 6, 1, m, (v) => ((m = v), draw())), slider("Voters", 1, 12, 1, n, (v) => ((n = v), draw())));
    draw();
  },

  drums(box) {
    let word = [];
    const svg = picture(box, "0 0 640 330", "Two figures, each made of seven tiles"), says = line(), names = "abc";
    const put = (f, [x, y]) => (f ? [430 + 88 * x, 205 - 88 * y] : [200 + 88 * x, 205 - 88 * y]);
    const draw = () => {
      svg.replaceChildren();
      const ends = [0, 1].map((f) => X.walk(f, word)), start = [6, 2];
      [0, 1].forEach((f) => {
        const now = ends[f][start[f]];
        X.FIGURES[f].forEach((t, i) => {
          const P = t.map((p) => put(f, p)), mid = [0, 1].map((k) => (P[0][k] + P[1][k] + P[2][k]) / 3);
          S("polygon", { points: P.join(" "), class: `tile ${i === now ? "tile--now" : ""}` }, svg);
          upto(3).forEach((s) => {
            const [p, q] = P.filter((_, k) => k !== s), pull = (u) => u.map((v, k) => v + 0.09 * (mid[k] - v));
            const [a, b] = [pull(p), pull(q)];
            S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: `door door--${names[s]}` }, svg);
          });
          label(svg, mid[0], mid[1] + 6, i + 1);
        });
      });
      const back = ends.map(X.home);
      say(says, `${word.length ? `The walk $${word.slice(-14).map((s) => names[s]).join("")}$${word.length > 14 ? " (its last sides)" : ""}.` : "No step yet."} In the first figure one comes home from $${back[0]}$ tiles, in the second from $${back[1]}$.`);
    };
    const go = (s) => () => (word.push(s), draw());
    box.append(says, buttons([["Through a", go(0)], ["Through b", go(1)], ["Through c", go(2)], ["Begin again", () => ((word = []), draw())]]));
    draw();
  },

  sift(box) {
    let which = "couples", note = "";
    const chains = {}, svg = picture(box, "0 0 640 250", "How many places each thing can reach when the earlier ones are held"), says = line(), more = el('<p class="says"></p>');
    const get = () => (chains[which] ??= X.chain(X.PACKS[which].gens));
    const draw = () => {
      svg.replaceChildren();
      const r = get().map((l) => Object.keys(l).length), n = r.length, w = 600 / n;
      r.forEach((v, i) => {
        S("rect", { x: 26 + w * i, y: 215 - 15 * v, width: w - 10, height: 15 * v, class: `bar ${v > 1 ? "bar--now" : ""}` }, svg);
        label(svg, 21 + w * (i + 0.5), 207 - 15 * v, v, "tag");
        label(svg, 21 + w * (i + 0.5), 240, i + 1, "small");
      });
      const big = r.filter((v) => v > 1), total = r.reduce((a, b) => a * b, 1);
      say(says, `$${big.join(" \\cdot ")} = ${String(total).replace(/\B(?=(\d{3})+$)/g, "\\,")}$ orders, of ${String(X.factorial(n)).replace(/\B(?=(\d{3})+$)/g, " ")}.`);
      say(more, note || "Take any order, and test whether it can be reached.");
    };
    const test = (g) => {
      const { step, place } = X.sifted(get(), g);
      note = place === null ? "This order can be reached: all could be brought back, one after the other." : `This order cannot be reached. The first ${step ? `$${step}$ can be brought back` : "one already fails"}${step ? `. Then number $${step + 1}$ would have to come from the place $${place + 1}$, and with the earlier ones held it cannot get there` : ""}.`;
      draw();
    };
    const mixed = () => {
      const l = upto(X.PACKS[which].gens[0].length);
      return l.map((x) => [Math.random(), x]).sort((a, b) => a[0] - b[0]).map(([, x]) => x);
    };
    const reached = () => upto(40).reduce((g) => X.after(X.PACKS[which].gens[Math.random() < 0.5 ? 0 : 1], g), upto(X.PACKS[which].gens[0].length));
    box.append(says, more, choice(Object.entries(X.PACKS).map(([id, p]) => [id, p.name]), which, (v) => ((which = v), (note = ""), draw())), buttons([["An order by chance", () => test(mixed())], ["Forty moves by chance", () => test(reached())]]));
    draw();
  },
};
