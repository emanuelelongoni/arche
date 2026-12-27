// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group, glide } from "../draw.js";
import * as X from "./math.js";

const coin = () => (Math.random() < 0.5 ? 1 : -1);
const pick = (list) => list[Math.floor(Math.random() * list.length)];
const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const times = (n) => (n === 0 ? "never" : n === 1 ? "once" : `${n} times`);
const path = (points) => points.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");
const hint = (text) => el(`<figcaption>${text}</figcaption>`);

export const pieces = {
  street(box) {
    let steps = [];
    const svg = picture(box, "0 0 640 300", "How far to the right of home the walker is, after each toss");
    const says = line();
    const draw = () => {
      const h = X.heights(steps), n = Math.max(20, steps.length), top = Math.max(5, ...h.map(Math.abs)) + 1;
      const x = (t) => 14 + (612 * t) / n, y = (v) => 150 - (136 * v) / top;
      svg.replaceChildren();
      S("line", { x1: 0, y1: 150, x2: 640, y2: 150, class: "home" }, svg);
      S("path", { d: path(h.map((v, t) => [x(t), y(v)])), class: `walk${n > 300 ? " walk--fine" : ""}` }, svg);
      const zero = h.flatMap((v, t) => (t && !v ? [t] : []));
      for (const t of zero) S("circle", { cx: x(t), cy: 150, r: n > 300 ? 4.5 : 7, class: "mark" }, svg);
      S("circle", { cx: x(steps.length), cy: y(h.at(-1)), r: 8, class: "walker" }, svg);
      S("text", { x: 6, y: 20, class: "small" }, svg).textContent = "right";
      S("text", { x: 6, y: 292, class: "small" }, svg).textContent = "left";
      const at = h.at(-1), heads = steps.filter((s) => s > 0).length;
      const where = at ? `${many(Math.abs(at), "house")} to the ${at > 0 ? "right" : "left"}` : "at home";
      const seen = zero.length ? `Home again ${times(zero.length)}, last after ${zero.at(-1)} tosses.` : "Not home again yet.";
      says.textContent = steps.length ? `${many(heads, "head")}, ${many(steps.length - heads, "tail")}: ${where}. ${seen}` : "Nobody has tossed yet. The walker is at home.";
      for (const b of more.children) b.disabled = steps.length >= 5000 && b.textContent !== "Begin again";
    };
    const go = (n, f = coin) => () => {
      for (let i = 0; i < n && steps.length < 5000; i++) steps.push(f());
      draw();
    };
    const more = buttons([["Heads", go(1, () => 1)], ["Tails", go(1, () => -1)], ["Toss a coin", go(1)], ["Toss 100 times", go(100)], ["Toss 1000 times", go(1000)], ["Begin again", () => ((steps = []), draw())]]);
    box.append(says, more);
    draw();
  },

  cut(box) {
    const N = 12, U = 48, V = 27;
    let steps, moved = false, s = 0;
    const svg = picture(box, `-30 ${-8 * V - 20} ${N * U + 60} ${12 * V + 40}`, "A walk that is cut into two parts, and the front part moved to the end");
    const says = line();
    const draw = () => {
      const h = X.heights(steps), k = X.lowest(steps), m = -h[k];
      svg.replaceChildren();
      for (let v = -4; v <= 8; v++) S("line", { x1: 0, x2: N * U, y1: -v * V, y2: -v * V, class: v ? "thin" : "home" }, svg);
      const rest = h.slice(k).map((v, i) => [(k + i - k * s) * U, -(v + m * s) * V]);
      const front = h.slice(0, k + 1).map((v, i) => [(i + (N - 2 * i) * s) * U, -(v + 2 * m * s) * V]);
      S("path", { d: path(rest), class: "walk" }, svg);
      S("path", { d: path(front), class: "walk walk--front" }, svg);
      const joint = s < 0.5 ? front[k] : rest.at(-1);
      if (s === 0 || s === 1) S("circle", { cx: joint[0], cy: joint[1], r: 9, class: "mark" }, svg);
      const start = s < 0.5 ? front[0] : rest[0], end = s < 0.5 ? rest.at(-1) : front[0];
      for (const [x, y] of [start, end]) S("circle", { cx: x, cy: y, r: 6, class: "walker" }, svg);
      says.textContent = moved ? `The new walk ends at the height ${2 * m}, and it never goes below its start. The parts are joined at the height ${m}.` : `This walk ends at home. It is lowest for the first time after ${many(k, "step")}, at the depth ${m}. There it is cut.`;
      act.children[0].textContent = moved ? "Put it back" : "Cut and move";
    };
    const fresh = () => {
      if (s !== 0 && s !== 1) return;
      do {
        steps = Array.from({ length: N }, coin);
      } while (!X.isLevel(steps) || Math.min(...X.heights(steps)) > -2 || Math.min(...X.heights(steps)) < -4);
      moved = false;
      s = 0;
      draw();
    };
    const act = buttons([["Cut and move", () => {
      if (s !== 0 && s !== 1) return;
      moved = !moved;
      glide(900, (v) => ((s = moved ? v : 1 - v), draw()));
    }], ["Another walk", fresh]]);
    box.append(says, act);
    fresh();
  },

  ring(box) {
    let n = 12, at = 0, rounds = 0, steps = 0, seen, now, busy = 0;
    const svg = picture(box, "-250 -250 500 500", "Houses in a ring, with a bar for the visits to each house in a round, on average");
    const side = el("<div></div>"), says = line();
    const spot = (i, r) => [Math.sin((2 * Math.PI * i) / n) * r, -Math.cos((2 * Math.PI * i) / n) * r];
    const clear = () => {
      at = rounds = steps = busy = 0;
      seen = Array(n).fill(0);
      now = Array(n).fill(0);
      draw();
    };
    const step = () => {
      at = (at + coin() + n) % n;
      busy++;
      now[at]++;
      if (at) return;
      rounds++;
      steps += busy;
      busy = 0;
      now.forEach((v, i) => (seen[i] += v));
      now.fill(0);
    };
    const draw = () => {
      svg.replaceChildren();
      S("circle", { r: 100, class: "ring" }, svg);
      for (let i = 0; i < n; i++) {
        const mean = rounds ? seen[i] / rounds : 0, [x1, y1] = spot(i, 116), [x2, y2] = spot(i, 116 + 60 * Math.min(mean, 2.15));
        if (mean) S("line", { x1, y1, x2, y2, class: `bar${i ? "" : " bar--home"}`, "stroke-width": n > 12 ? 16 : 24 }, svg);
      }
      S("circle", { r: 176, class: "one" }, svg);
      for (let i = 0; i < n; i++) {
        const [cx, cy] = spot(i, 100);
        S("circle", { cx, cy, r: n > 12 ? 9 : 13, class: i === at ? "walker" : i ? "house" : "house house--home" }, svg);
      }
      S("text", { y: -4, class: "middle" }, svg).textContent = "home";
      S("text", { y: 18, class: "middle" }, svg).textContent = "is at the top";
      const far = seen[n / 2] / (rounds || 1), near = seen[1] / (rounds || 1);
      says.innerHTML = rounds
        ? `${many(rounds, "round")}, with ${(steps / rounds).toFixed(2)} steps on average.<br>Visits per round next door: ${near.toFixed(2)}. On the opposite side: ${far.toFixed(2)}.`
        : `No round is finished yet. ${many(busy, "step")} so far.<br>The dashed circle stands for one visit per round.`;
    };
    const round = (k) => () => {
      for (let i = 0; i < k; i++) do step(); while (at);
      draw();
    };
    side.append(hint("Each bar shows how often the house is visited in a round, on average."), says, choice([[8, "8 houses"], [12, "12 houses"], [20, "20 houses"]], n, (v) => ((n = v), clear())), buttons([["One step", () => (step(), draw())], ["One round", round(1)], ["1000 rounds", round(1000)], ["Begin again", clear]]));
    box.append(side);
    clear();
  },

  coins(box) {
    const T = 1000;
    let one = [0], two = [0];
    const map = picture(box, "-200 -200 400 400", "The walker on the turned map of the town");
    const side = el("<div></div>"), rows = picture(side, "0 0 480 150", "Moments at which the coins are level"), says = line();
    const draw = () => {
      const n = one.length - 1, far = Math.max(6, ...one.map(Math.abs), ...two.map(Math.abs)) + 1, U = 200 / far;
      map.replaceChildren();
      const gap = far > 30 ? 10 : 2;
      for (let c = -2 * far - (far % 2); c <= 2 * far + 2; c += gap) {
        S("line", { x1: -200, y1: c * U + 200, x2: 200, y2: c * U - 200, class: "thin" }, map);
        S("line", { x1: -200, y1: c * U - 200, x2: 200, y2: c * U + 200, class: "thin" }, map);
      }
      const at = (t) => [two[t] * U, -one[t] * U];
      S("path", { d: path(one.map((_, t) => at(t))), class: `walk${n > 300 ? " walk--fine" : ""}` }, map);
      S("circle", { r: 9, class: "mark" }, map);
      S("circle", { cx: at(n)[0], cy: at(n)[1], r: 8, class: "walker" }, map);
      rows.replaceChildren();
      const long = [40, 200, 1000].find((v) => n <= v), x = (t) => 4 + (472 * t) / long, count = [0, 0, 0];
      ["first coin level", "second coin level", "both level"].forEach((name, r) => {
        S("text", { x: 0, y: 14 + 50 * r, class: "small" }, rows).textContent = name;
        S("line", { x1: 0, x2: 480, y1: 40 + 50 * r, y2: 40 + 50 * r, class: "axis" }, rows);
        for (let t = 1; t <= n; t++) {
          if (!(r === 0 ? !one[t] : r === 1 ? !two[t] : !one[t] && !two[t])) continue;
          count[r]++;
          S("line", { x1: x(t), x2: x(t), y1: 22 + 50 * r, y2: 40 + 50 * r, class: r === 2 ? "tick tick--both" : "tick", "stroke-width": long > 200 && r < 2 ? 1.6 : 4 }, rows);
        }
      });
      says.textContent = `After ${many(n, "toss", "tosses")}: the first coin was level ${times(count[0])}, the second ${times(count[1])}, and both together ${times(count[2])}.`;
      for (const b of [...act.children].slice(0, 3)) b.disabled = n >= T;
    };
    const go = (k) => () => {
      for (let i = 0; i < k && one.length <= T; i++) one.push(one.at(-1) + coin()), two.push(two.at(-1) + coin());
      draw();
    };
    const act = buttons([["Toss both", go(1)], ["20 times", go(20)], ["To 1000", go(T)], ["Begin again", () => ((one = [0]), (two = [0]), draw())]]);
    side.append(says, act);
    box.append(side);
    draw();
  },

  string(box) {
    const letters = ["a", "A", "b", "B"], way = { a: [1, 0], A: [-1, 0], b: [0, -1], B: [0, 1] };
    const tex = (w) => [...w].map((c) => (c === c.toLowerCase() ? c : `${c.toLowerCase()}^{-1}`)).join("\\,");
    let word, all, plane;
    const wall = picture(box, "-300 -150 600 250", "Two nails with the string"), maps = el('<div class="maps"></div>');
    const town = el("<div><p>Only the turns are counted</p></div>"), tree = el("<div><p>The whole word is kept</p></div>");
    const left = picture(town, "-100 -100 200 200", "The town, with the walker's way"), right = picture(tree, "-100 -100 200 200", "A tree with four streets at each place, with the walker's way");
    maps.append(town, tree);
    const says = el('<div class="says" aria-live="polite"></div>');
    // places in the tree: each street is half as long as the one before
    const place = (w) => [...w].reduce(([x, y, l], c) => [x + way[c][0] * l, y + way[c][1] * l, l / 2], [0, 0, 48]);
    const grow = (w, depth) => {
      if (!depth) return;
      const [x, y] = place(w);
      for (const c of letters) {
        if (w.at(-1) === X.opposite(c)) continue;
        const [x2, y2] = place(w + c);
        S("line", { x1: x, y1: y, x2, y2, class: "thin" }, right);
        grow(w + c, depth - 1);
      }
    };
    grow("", 6);
    const mine = group(right);
    const draw = () => {
      wall.replaceChildren();
      const most = 9, short = word.slice(0, most);
      for (const x of [-130, 130]) S("line", { x1: x, y1: 0, x2: x, y2: 100, class: "drop" }, wall);
      [...short].forEach((c, i) => {
        const low = c.toLowerCase(), cx = low === "a" ? -130 : 130, r = 16 + (54 * (i + 1)) / Math.max(4, short.length), turn = c === low ? 1 : -1;
        // from the hand to one side of the nail, round it, and back
        S("path", { d: `M0 -140 C ${cx / 3} -120 ${cx - turn * r} ${-r * 1.4} ${cx - turn * r} 0 A ${r} ${r} 0 0 ${turn > 0 ? 0 : 1} ${cx + turn * r} 0 C ${cx + turn * r} ${-r * 1.4} ${cx / 3} -120 0 -140`, class: `rope rope--${low}` }, wall);
        S("path", { d: `M${cx + turn * 6} ${r - 6} l${-turn * 9} 6 l${turn * 9} 6`, class: `tip rope--${low}` }, wall);
      });
      for (const x of [-130, 130]) S("circle", { cx: x, r: 7, class: "nail" }, wall);
      S("circle", { cy: -140, r: 8, class: "mark" }, wall);
      if (word.length > most) [`first ${most} of`, `${word.length} letters`].forEach((s, i) => (S("text", { y: 40 + 24 * i, class: "middle" }, wall).textContent = s));

      left.replaceChildren();
      const far = Math.max(4, ...plane.map(([x, y]) => Math.max(Math.abs(x), Math.abs(y)))) + 1, U = 100 / far;
      for (let c = -far; c <= far; c++) S("path", { d: `M${c * U} -100V100M-100 ${c * U}H100`, class: "thin" }, left);
      S("path", { d: path(plane.map(([x, y]) => [x * U, y * U])), class: "way" }, left);
      S("circle", { r: 5, class: "mark" }, left);
      S("circle", { cx: plane.at(-1)[0] * U, cy: plane.at(-1)[1] * U, r: 4.5, class: "walker" }, left);

      mine.replaceChildren();
      S("path", { d: path([...all.slice(0, 1), ...all].map((w) => place(w))), class: "way" }, mine);
      S("circle", { r: 5, class: "mark" }, mine);
      const [x, y] = place(word);
      S("circle", { cx: x, cy: y, r: 4.5, class: "walker" }, mine);

      const [l, r] = X.turns(word), shown = word.length > 12 ? `\\cdots\\,${tex(word.slice(-10))}` : tex(word);
      says.innerHTML = `<p>${word ? `The word: ${inline(`$${shown}$`)}` : "The word is empty."}</p><p>Turns round the left nail: ${String(l).replace("-", "−")}, round the right nail: ${String(r).replace("-", "−")}. ${word ? (l || r ? "The string is held." : "No turns are left, and still the string is held.") : "The string is loose."}</p>`;
    };
    const add = (c) => {
      word = X.add(word, c);
      all.push(word);
      const [x, y] = plane.at(-1);
      plane.push([x + way[c][0], y + way[c][1]]);
    };
    const clear = () => {
      word = "";
      all = [""];
      plane = [[0, 0]];
      draw();
    };
    box.append(says, maps, buttons(letters.map((c) => [`$${tex(c)}$`, () => (add(c), draw())])), buttons([["At random", () => (add(pick(letters)), draw())], ["20 at random", () => (Array.from({ length: 20 }, () => add(pick(letters))), draw())], ["Begin again", clear]]));
    clear();
  },

  squares(box) {
    const K = 12, on = X.moron.map(() => true), names = ["", "A", "B", "C", "D"], start = [1, 2, 3, 4];
    let h = [...X.right], sent = [0, 0, 0, 0, 0], good = [0, 0, 0, 0, 0], from = 2;
    const svg = picture(box, `-34 -8 ${33 * K + 68} ${32 * K + 16}`, "Nine squares between six horizontal lines"), side = el("<div></div>");
    const area = line(), tally = el('<table class="tally"><thead><tr><th>Line</th><th>Height</th><th>Walkers</th><th>Top first</th></tr></thead><tbody></tbody></table>');
    // where each square hangs: from the left wall, from the right wall, or beside its neighbour
    const lay = () => {
      const w = X.moron.map(([i, j]) => Math.abs(h[i] - h[j]));
      return [0, 33 - w[1], 33 - w[1], 33 - w[3], 0, w[4], w[4], 33 - w[8], 33 - w[8]].map((x, k) => [x, w[k]]);
    };
    const draw = () => {
      svg.replaceChildren();
      const fits = h.every((v, i) => Math.abs(v - X.right[i]) < 0.02);
      lay().forEach(([x, w], k) => {
        const [i, j] = X.moron[k], top = 32 - Math.max(h[i], h[j]);
        S("rect", { x: x * K, y: top * K, width: w * K, height: w * K, class: `tile${fits ? "" : " tile--off"}` }, svg);
        if (w > 1.7) S("text", { x: (x + w / 2) * K, y: (top + w / 2) * K + 7, class: "side", "font-size": Math.min(24, 7 + w * 2.4) }, svg).textContent = Math.abs(w - Math.round(w)) < 0.02 ? Math.round(w) : w.toFixed(1);
      });
      S("rect", { x: 0, y: 0, width: 33 * K, height: 32 * K, class: "frame" }, svg);
      for (const i of start) {
        const y = (32 - h[i]) * K, right = i === 1 || i === 4;
        const [x1, x2] = { 1: [18, 33], 2: [0, 18], 3: [14, 25], 4: [24, 33] }[i];
        S("line", { x1: x1 * K, x2: x2 * K, y1: y, y2: y, class: "level" }, svg);
        S("line", { x1: right ? x2 * K : -7, x2: right ? 33 * K + 7 : x1 * K, y1: y, y2: y, class: "lead" }, svg);
        S("text", { x: right ? 33 * K + 20 : -20, y: y + 7, class: "middle middle--name" }, svg).textContent = names[i];
      }
      area.textContent = `Sum of the areas: ${X.area(h).toFixed(1)}. ${fits ? "The squares fit." : "The squares do not fit."}`;
    };
    const count = () => {
      tally.tBodies[0].innerHTML = start.map((i) => `<tr><td>${names[i]}</td><td>${X.right[i]} of 32</td><td>${sent[i]}</td><td>${sent[i] ? `${((100 * good[i]) / sent[i]).toFixed(1)}%` : ""}</td></tr>`).join("");
    };
    const send = () => {
      for (let k = 0; k < 1000; k++) {
        let at = from;
        while (at && at < 5) at = pick(X.moron.flatMap(([a, b]) => (a === at ? [b] : b === at ? [a] : [])));
        sent[from]++;
        good[from] += at === 0;
      }
      count();
    };
    const bars = start.map((i) => slider(`Line ${names[i]}`, 0, 32, 0.5, h[i], (v) => ((h[i] = v), draw())));
    const show = () => (bars.forEach((b, k) => (b.querySelector("input").value = h[start[k]])), draw());
    const rest = () => {
      const old = [...h], goal = X.right;
      glide(900, (t) => {
        // the four lines go to the mean of their neighbours, round after round
        h = t < 1 ? X.settle(old, on, Math.floor(t * 14)) : [...goal];
        show();
      });
    };
    side.append(hint("Walkers start from one line and go from square to square."), choice(start.map((i) => [i, `From ${names[i]}`]), from, (v) => (from = v)), buttons([["Send 1000 walkers", send]]), tally, hint("Move the lines. Each square keeps to its two lines."), ...bars, area, buttons([["Let them settle", rest]]));
    box.append(side);
    draw();
    count();
  },

  mayor(box) {
    const R = 4, U = 50, all = X.streets(R), open = X.chances(R, all).product;
    let shut = new Set();
    const svg = picture(box, `${-R * U - 24} ${-R * U - 24} ${2 * R * U + 48} ${2 * R * U + 48}`, "A town with streets that can be closed");
    svg.removeAttribute("role");
    const side = el("<div></div>"), says = el('<div class="says" aria-live="polite"></div>');
    const lines = all.map(([a, b, c, d], k) => {
      const g = group(svg), at = { x1: a * U, y1: -b * U, x2: c * U, y2: -d * U };
      const wide = b === d; // the part that can be pressed keeps away from the corners
      S("rect", { x: a * U + (wide ? 9 : -13), y: -d * U + (wide ? -13 : 9), width: wide ? U - 18 : 26, height: wide ? 26 : U - 18, class: "reach" }, g);
      const l = S("line", { ...at, class: "road" }, g);
      press(g, "", () => {
        shut.has(k) ? shut.delete(k) : shut.add(k);
        draw();
      });
      return [g, l];
    });
    const dots = group(svg);
    const draw = () => {
      const left = all.filter((_, k) => !shut.has(k)), c = X.chances(R, left);
      lines.forEach(([g, l], k) => {
        l.setAttribute("class", `road${shut.has(k) ? " road--shut" : ""}`);
        g.setAttribute("aria-label", `Street from ${all[k].slice(0, 2)} to ${all[k].slice(2)}, ${shut.has(k) ? "closed" : "open"}`);
      });
      dots.replaceChildren();
      for (let x = -R; x <= R; x++)
        for (let y = -R; y <= R; y++) {
          if (X.dist(x, y) > R) continue;
          const edge = X.dist(x, y) === R, v = c.h(x, y);
          S("circle", { cx: x * U, cy: -y * U, r: x || y ? (edge ? 7 : 4 + 9 * (v ?? 0)) : 15, class: x || y ? (edge ? "edge" : v === undefined ? "corner corner--cut" : "corner") : "mark" }, dots);
        }
      if (!c.deg) says.innerHTML = "<p>All streets at home are closed. That is against the rules.</p><p>Open one of them.</p>";
      else
        says.innerHTML = `<p>The chance to reach the border before home: <b>${c.e.toFixed(3)}</b>. In the open town it is ${(open / 4).toFixed(3)}.</p><p>Times ${many(c.deg, "open street")} at home: <b>${c.product.toFixed(3)}</b>. In the open town it is ${open.toFixed(3)}.</p>`;
    };
    const plan = (f) => () => ((shut = new Set(all.flatMap((s, k) => (f(...s) ? [k] : [])))), draw());
    // a spiral: from home one long corridor to the border
    const way = ["0,0", "1,0", "1,1", "0,1", "-1,1", "-1,0", "-1,-1", "0,-1", "1,-1", "2,-1", "2,0", "2,1", "3,1"];
    const inWay = (p, q) => way.some((w, i) => (w === p && way[i + 1] === q) || (w === q && way[i + 1] === p));
    side.append(hint("The larger a black point, the more surely one comes home from there before reaching the border."), says, buttons([["Open all", plan(() => false)], ["A comb", plan((a, b, c, d) => b === d && b !== 0)], ["A corridor", plan((a, b, c, d) => !inWay(`${a},${b}`, `${c},${d}`))], ["Close ten by chance", () => {
      const free = all.map((_, k) => k).filter((k) => !shut.has(k) && X.dist(all[k][0], all[k][1]) && X.dist(all[k][2], all[k][3])).sort(() => Math.random() - 0.5);
      free.slice(0, 10).forEach((k) => shut.add(k));
      draw();
    }]]));
    box.append(side);
    draw();
  },

  fan(box) {
    let d = 2, J = 1;
    const svg = picture(box, "0 0 600 470", "Rays from home that split at the end of each stage"), side = el("<div></div>"), says = el('<div class="says" aria-live="polite"></div>');
    const at = { 2: [[1, 0], [0, -1]], 3: [[1, -0.1], [0.5, -0.42], [0.06, -1]] };
    const draw = () => {
      const long = 2 ** (J + 1) - 1, U = 420 / long;
      const spot = (p) => p.reduce(([x, y], c, k) => [x + c * at[d][k][0] * U, y + c * at[d][k][1] * U], [d === 2 ? 90 : 90, 445]);
      svg.replaceChildren();
      const rays = X.fan(d, J);
      for (const r of [...rays].reverse()) {
        const [x1, y1] = spot(r.from), [x2, y2] = spot(r.to);
        S("line", { x1, y1, x2, y2, class: "ray", "stroke-width": Math.max(1.3, 15 * d ** (-0.62 * r.stage)) }, svg);
      }
      if (J < (d === 2 ? 4 : 3)) for (const r of rays) if (r.stage < J) S("circle", { cx: spot(r.to)[0], cy: spot(r.to)[1], r: 4, class: "walker" }, svg);
      S("circle", { cx: 90, cy: 445, r: 11, class: "mark" }, svg);
      const k = d ** (J + 1);
      says.innerHTML = `<p>Stage ${J}: ${k} rays with ${many(2 ** J, "street")} each. The way uses each of these streets with the chance 1 in ${k}.</p><p>Sum of the squares of the chances, over all streets drawn: <b>${X.crowding(d, J).toFixed(3)}</b>.</p>`;
      act.children[0].disabled = J === 0;
      act.children[1].disabled = J === (d === 2 ? 4 : 3);
    };
    const act = buttons([["One stage less", () => (J--, draw())], ["One stage more", () => (J++, draw())]]);
    side.append(choice([[2, "In the plane"], [3, "In space"]], d, (v) => ((d = v), (J = Math.min(J, d === 2 ? 4 : 3)), draw())), says, act);
    box.append(side);
    draw();
  },
};
