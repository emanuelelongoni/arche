// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, group, glide } from "../draw.js";
import * as X from "./math.js";

/** The colours of the style sheet, for what is drawn on a canvas. */
const TONE = { "--ink": "#0f1720", "--rule": "#0f172026", "--gold": "#ffb000", "--part1": "#7d5200", "--part2": "#1779a8", "--part3": "#c2411c", "--part4": "#5b4bb0", "--part5": "#eee6d8" };
const css = (name) => TONE[name];
const pts = (p) => p.map(([x, y]) => `${x.toFixed(4)},${(-y).toFixed(4)}`).join(" ");
/** The colour of the inquiry. A piece is drawn once before it is on the page, where it has no style yet. */
const youOf = (box) => getComputedStyle(box).getPropertyValue("--you").trim() || "#7d5200";
/** A canvas that is sharp on a fine screen, drawn in units of its own width. */
const sheet = (w, h, label) => {
  const cv = el(`<canvas width="${2 * w}" height="${2 * h}" role="img" aria-label="${label}"></canvas>`), c = cv.getContext("2d");
  c.scale(2, 2);
  return [cv, c];
};
const tones = () => ({ a: css("--part1"), A: css("--part2"), b: css("--part3"), B: css("--part4"), "": css("--ink") });
const say = (w) => (w ? [...w].map((c) => ({ a: "a", A: "a^-", b: "b", B: "b^-" })[c]).join("\\,") : "e");
let made = 0;

export const pieces = {
  sixtyfour(box) {
    let a = 5, u = 0, shown = false, run = 0;
    const side = 8, id = `cut${++made}`;
    const svg = picture(box, "-0.4 -8.5 14.8 8.9", "The four pieces");
    const says = line();
    const draw = () => {
      svg.replaceChildren();
      const b = side - a, defs = S("defs", {}, svg);
      X.puzzle(a, b).forEach((p, i) => {
        S("polygon", { points: pts(p.at) }, S("clipPath", { id: `${id}-${i}` }, defs));
        const g = group(svg, { transform: `translate(${p.from[0] + (p.to[0] - p.from[0]) * u} ${-(p.from[1] + (p.to[1] - p.from[1]) * u)}) rotate(${-p.turn * u}) translate(${-p.from[0]} ${p.from[1]})` });
        const board = group(g, { "clip-path": `url(#${id}-${i})` });
        S("rect", { x: 0, y: -side, width: side, height: side, class: `wood wood--${i}` }, board);
        for (let x = 0; x < side; x++) for (let y = 0; y < side; y++) if ((x + y) % 2) S("rect", { x, y: -y - 1, width: 1, height: 1, class: "shade" }, board);
        S("polygon", { points: pts(p.at), class: "edge" }, g);
      });
      const d = a * a - a * b - b * b, near = Math.abs(d) < 0.005;
      if (shown && u === 1) S("polygon", { points: pts(X.gap(a, b)), class: d > 0 ? "open" : "twice" }, svg);
      const w = (v) => +v.toFixed(2);
      says.innerHTML = inline(
        u < 1 ? `The square: $8 \\cdot 8 = 64$.` : `The rectangle: $${near ? "4.944\\ldots \\cdot 12.944\\ldots = 64" : `${w(a)} \\cdot ${w(2 * a + b)} = ${w(a * (2 * a + b))}`}$.${shown ? (near ? " The pieces fit." : d > 0 ? ` A gap of $${w(d)}$ is left open.` : ` The pieces overlap by $${w(-d)}$.`) : ""}`,
      );
    };
    const go = async (to) => {
      if (u === to) return;
      const me = ++run, from = u;
      await glide(900, (v) => me === run && ((u = from + (to - from) * v), draw()));
    };
    const row = buttons([
      ["The rectangle", () => go(1)],
      ["The square", () => go(0)],
      ["What is wrong?", () => ((shown = !shown), row.lastChild.setAttribute("aria-pressed", shown), draw())],
    ]);
    const cut = slider("The cut", 4.5, 5.5, 0.001, a, (v) => (run++, (u = u > 0.5 ? 1 : 0), (a = v), draw()));
    box.append(says, row, cut, buttons([["Cut at $5$", () => setCut(5)], ["Cut at the golden ratio", () => setCut((8 * (Math.sqrt(5) - 1)) / 2)]]));
    const setCut = (v) => (run++, (u = u > 0.5 ? 1 : 0), (cut.querySelector("input").value = v), (a = v), draw());
    draw();
  },

  recut(box) {
    const a = 3, b = 2;
    let k = 2;
    const svg = picture(box, "-0.5 -4.7 15 5.2", "Two pavings of the plane, one over the other");
    const says = line();
    const draw = () => {
      svg.replaceChildren();
      for (let n = -1; n < 3; n++)
        for (let m = -8; m < 9; m++) {
          const v = [m * a + ((n * k) % a), n * b];
          S("polygon", { points: pts(X.shift(X.lean(a, b, 0), v)), class: "pave" }, svg);
        }
      for (let n = -1; n < 3; n++) for (let m = -9; m < 9; m++) S("polygon", { points: pts(X.shift(X.lean(a, b, k), [m * a + ((n * k) % a), n * b])), class: "pave pave--lean" }, svg);
      const all = X.recut(a, b, k), above = [k % a, b]; // the leaning tile is shown one row higher, where it hides nothing
      all.forEach((p, i) => {
        S("polygon", { points: pts(p.at), class: `bit bit--${i % 4}` }, svg);
        S("polygon", { points: pts(X.shift(X.shift(p.at, p.back), above)), class: `bit bit--${i % 4}` }, svg);
      });
      S("polygon", { points: pts(X.lean(a, b, 0)), class: "edge edge--thick" }, svg);
      S("polygon", { points: pts(X.shift(X.lean(a, b, k), above)), class: "edge edge--thick" }, svg);
      says.textContent = all.length === 1 ? "One piece. The two tiles are the same." : `${all.length} pieces. The same colour is the same piece, below in the upright tile, above in the leaning one.`;
    };
    box.append(says, slider("Lean", 0, 8, 0.05, k, (v) => ((k = v), draw())));
    draw();
  },

  dots(box) {
    let fig = X.figures.square, n = 8, w = 0;
    const W = 560, [cv, c] = sheet(W, W, "A figure on a field of dots");
    const says = line();
    const draw = () => {
      const at = (x, y) => [W / 2 + x * 175, W / 2 - y * 175], cs = Math.cos(w), sn = Math.sin(w);
      c.clearRect(0, 0, W, W);
      c.beginPath();
      fig.edge.forEach(([x, y]) => c.lineTo(...at(cs * x - sn * y, sn * x + cs * y)));
      c.closePath();
      c.fillStyle = css("--part5");
      c.fill();
      const r = Math.max(0.8, Math.min(5, 26 / n + 0.4)), ink = css("--ink"), you = youOf(box);
      const count = X.dots(fig, n, w, (x, y, on) => {
        const [u, v] = at(x, y);
        if (u < -4 || v < -4 || u > W + 4 || v > W + 4) return;
        c.globalAlpha = on ? 1 : 0.28;
        c.fillStyle = on ? you : ink;
        c.beginPath();
        c.arc(u, v, on ? r : r * 0.6, 0, 7);
        c.fill();
      });
      c.globalAlpha = 1;
      says.innerHTML = inline(`$${count}$ dots, and $\\frac{${count}}{${n}^2} = ${(count / (n * n)).toFixed(4)}$.`);
    };
    const side = el("<div></div>");
    side.append(
      choice(Object.entries(X.figures).map(([k, f]) => [k, f.name]), "square", (k) => ((fig = X.figures[k]), draw())),
      slider("Finer", 2, 60, 1, n, (v) => ((n = v), draw())),
      slider("Turn", 0, 90, 1, 0, (v) => ((w = (v * Math.PI) / 180), draw())),
      says,
      buttons([["Show the area", () => (area.textContent = `The square ${X.figures.square.size.toFixed(4)}, the disc ${X.figures.disc.size.toFixed(4)}, the cat ${X.figures.cat.size.toFixed(4)}.`)]]),
    );
    const area = el('<p class="quiet"></p>');
    side.append(area);
    box.append(cv, side);
    draw();
  },

  tile(box) {
    const w = 4, h = 3, q = 32, N = w * q, M = h * q;
    let ink = new Uint8Array(N * M), rub = false, last = null;
    const cv = el(`<canvas width="${N * 6}" height="${M * 6}" class="paper" role="img" aria-label="Squared paper, four squares by three"></canvas>`), c = cv.getContext("2d");
    const one = el(`<canvas width="${q * 10}" height="${q * 10}" role="img" aria-label="All squares laid on one"></canvas>`), d = one.getContext("2d");
    const says = line();
    const draw = () => {
      const you = youOf(box), gold = css("--gold"), tile = X.pile(ink, w, h, q);
      c.clearRect(0, 0, cv.width, cv.height);
      for (let y = 0; y < M; y++)
        for (let x = 0; x < N; x++)
          if (ink[y * N + x]) (c.fillStyle = tile[(y % q) * q + (x % q)] > 1 ? gold : you), c.fillRect(x * 6, y * 6, 6, 6);
      c.fillStyle = css("--ink");
      for (let i = 1; i < w; i++) c.fillRect(i * q * 6 - 1, 0, 2, M * 6);
      for (let i = 1; i < h; i++) c.fillRect(0, i * q * 6 - 1, N * 6, 2);
      d.clearRect(0, 0, one.width, one.height);
      let most = 0, free = 0;
      tile.forEach((v, i) => {
        most = Math.max(most, v);
        free += !v;
        if (v) (d.fillStyle = v > 1 ? gold : you), d.fillRect((i % q) * 10, Math.floor(i / q) * 10, 10, 10);
      });
      const size = ink.reduce((s, v) => s + v, 0) / (q * q);
      says.textContent = `Painted: ${size.toFixed(3)} squares. ${most > 1 ? `Yellow places lie on each other${most > 2 ? `, up to ${most} at one place` : ""}.` : free ? "Nothing lies on anything yet." : "The tile is full, and nothing lies on anything."}${size > 1 ? " It is more than one square." : ""}`;
    };
    const dot = (x, y, r = 4) => {
      for (let j = Math.max(0, y - r); j <= Math.min(M - 1, y + r); j++) for (let i = Math.max(0, x - r); i <= Math.min(N - 1, x + r); i++) if ((i - x) ** 2 + (j - y) ** 2 <= r * r) ink[j * N + i] = rub ? 0 : 1;
    };
    const spot = (e) => {
      const r = cv.getBoundingClientRect();
      return [Math.floor(((e.clientX - r.left) / r.width) * N), Math.floor(((e.clientY - r.top) / r.height) * M)];
    };
    cv.addEventListener("pointerdown", (e) => (cv.setPointerCapture(e.pointerId), (last = spot(e)), dot(...last), draw()));
    cv.addEventListener("pointermove", (e) => {
      if (!last) return;
      const p = spot(e), k = Math.max(1, Math.ceil(Math.hypot(p[0] - last[0], p[1] - last[1]) / 2));
      for (let i = 1; i <= k; i++) dot(Math.round(last[0] + ((p[0] - last[0]) * i) / k), Math.round(last[1] + ((p[1] - last[1]) * i) / k));
      last = p;
      draw();
    });
    for (const t of ["pointerup", "pointercancel"]) cv.addEventListener(t, () => (last = null));
    const fill = (f) => () => {
      ink = new Uint8Array(N * M);
      if (f) for (let y = 0; y < M; y++) for (let x = 0; x < N; x++) ink[y * N + x] = f((x + 0.5) / q, (y + 0.5) / q) ? 1 : 0;
      draw();
    };
    const disc = (r) => (x, y) => (x - 2) ** 2 + (y - 1.5) ** 2 < r * r;
    // the tile, cut into nine parts that lie in different squares
    const spread = (x, y) => {
      const i = Math.floor((x % 1) * 3), j = Math.floor((y % 1) * 3), k = (i * 5 + j * 7) % 12;
      return Math.floor(x) === k % 4 && Math.floor(y) === Math.floor(k / 4);
    };
    const side = el("<div></div>");
    const row = buttons([["Rub out", () => ((rub = !rub), row.firstChild.setAttribute("aria-pressed", rub))], ["Empty", fill()], ["A disc of 0.8 squares", fill(disc(Math.sqrt(0.8 / Math.PI)))], ["A disc of 1.5 squares", fill(disc(Math.sqrt(1.5 / Math.PI)))], ["A tile, taken apart", fill(spread)]]);
    side.append(el('<p class="quiet">All squares on one:</p>'), one);
    box.append(cv, side, says, row);
    fill(disc(0.4))();
  },

  budget(box) {
    let money = 0.5, way = "fractions", cover = [], win = [0, 1], steps = 0;
    const N = 200, W = 640;
    const svg = picture(box, `0 0 ${W} 196`, "The stick with what was bought, and the part that is looked at");
    const says = line();
    const buy = {
      fractions: () => X.fractions(N).map(([p, q], k) => ((r) => [p / q - r, p / q + r])(money / 2 ** (k + 2))),
      even: () => Array.from({ length: 12 }, (_, k) => [(k + 0.5 - money / 2) / 12, (k + 0.5 + money / 2) / 12]),
      chance: () => {
        const w = Array.from({ length: 16 }, () => Math.random() ** 2), s = w.reduce((x, y) => x + y);
        return w.map((v) => ((l, m) => [m, m + l])((v / s) * money, Math.random() * (1 - (v / s) * money)));
      },
    };
    const draw = () => {
      const [a, b] = win, m = (a + b) / 2, z = (x) => 10 + ((x - a) / (b - a)) * (W - 20), s = (x) => 10 + x * (W - 20);
      svg.replaceChildren();
      S("rect", { x: 10, y: 14, width: W - 20, height: 22, class: "stick" }, svg);
      for (const [u, v] of cover) S("rect", { x: s(Math.max(0, u)), y: 14, width: Math.max(0.4, (Math.min(1, v) - Math.max(0, u)) * (W - 20)), height: 22, class: "bought" }, svg);
      S("rect", { x: s(a) - 1, y: 9, width: Math.max(2, (b - a) * (W - 20) + 2), height: 32, class: "look" }, svg);
      S("path", { d: `M${s(a)} 42L10 84M${s(b)} 42L${W - 10} 84`, class: "thin" }, svg);
      S("rect", { x: 10, y: 86, width: W - 20, height: 44, class: "stick" }, svg);
      for (const [u, v] of cover) if (v > a && u < b) S("rect", { x: z(Math.max(a, u)), y: 86, width: ((Math.min(b, v) - Math.max(a, u)) / (b - a)) * (W - 20), height: 44, class: "bought" }, svg);
      S("line", { x1: z(m), y1: 80, x2: z(m), y2: 136, class: "middle" }, svg);
      const part = (u, v) => X.paid(cover, u, v) / (v - u), l = part(a, m), r = part(m, b);
      [[l, a, m], [r, m, b]].forEach(([p, u, v]) => (S("text", { x: (z(u) + z(v)) / 2, y: 160, "text-anchor": "middle", class: "small" }, svg).textContent = `paid ${(100 * p).toFixed(1)} %`));
      const less = X.half(cover, win)[0] === a ? "left" : "right", free = X.paid(cover, a, b) === 0;
      S("text", { x: less === "left" ? (10 + W / 2) / 2 : (W / 2 + W - 10) / 2, y: 186, "text-anchor": "middle", class: "small small--go" }, svg).textContent = free ? "" : "less was paid here";
      says.innerHTML = free
        ? inline(`Here nothing at all was bought. The number $${m.toFixed(Math.min(12, steps + 2))}$ is not covered.`)
        : `Spent: ${X.paid(cover, -1, 2).toFixed(3)}. ${steps ? `After ${steps} ${steps === 1 ? "halving" : "halvings"}: in` : "In"} this part, ${(100 * part(a, b)).toFixed(1)} % of the length was paid.`;
      next.disabled = free;
    };
    const fresh = () => ((cover = buy[way]()), (win = [0, 1]), (steps = 0), draw());
    const row = buttons([["Go to the half with less", () => ((win = X.half(cover, win)), steps++, draw())], ["Back to the whole stick", () => ((win = [0, 1]), (steps = 0), draw())], ["Buy again", fresh]]);
    const next = row.firstChild;
    box.append(
      el(`<figcaption>Above the whole stick, below the part that is looked at, enlarged. What was bought is dark. Where two purchases lie on each other, both are paid.</figcaption>`),
      says,
      row,
      slider("Spend", 0.05, 0.99, 0.01, money, (v) => ((money = v), fresh())),
      choice([["fractions", `Cover the first ${N} fractions`], ["even", "Evenly"], ["chance", "Anywhere"]], way, (v) => ((way = v), fresh())),
    );
    fresh();
  },

  pattern(box) {
    let pat = "1011", from = 0;
    const D = 12, W = 640, H = 300, [cv, c] = sheet(W, H, "For each number of tosses, the parts of the stick in which the pattern has come");
    const says = line(), row = el('<div class="buttons"></div>');
    const draw = () => {
      const you = youOf(box);
      c.clearRect(0, 0, W, H);
      for (let n = 1; n <= D; n++) {
        const y = ((n - 1) * H) / D, k = 2 ** n;
        c.fillStyle = css("--part5");
        c.fillRect(0, y, W, H / D - 3);
        c.fillStyle = you;
        const on = X.contains(n, pat);
        for (let i = 0; i < k; i++) {
          if (!on[i]) continue;
          let j = i;
          while (on[j + 1]) j++;
          c.fillRect((i * W) / k, y, ((j + 1 - i) * W) / k, H / D - 3);
          i = j;
        }
      }
      row.replaceChildren(
        ...[...pat].map((s, i) => {
          const b = el(`<button type="button" class="coin" aria-label="Toss ${i + 1} of the pattern is ${s}, change it">${s}</button>`);
          b.addEventListener("click", () => ((pat = pat.slice(0, i) + (s === "1" ? "0" : "1") + pat.slice(i + 1)), draw(), row.children[i].focus()));
          return b;
        }),
        more,
        less,
      );
      more.disabled = pat.length >= 6;
      less.disabled = pat.length <= 1;
      const pc = (n) => {
        const v = 100 * X.chance(n, pat);
        return v > 99.99 ? "more than 99.99 %" : `${v.toFixed(2)} %`;
      };
      says.textContent = `The pattern has come: after ${D} tosses in ${pc(D)} of the stick, after 100 tosses in ${pc(100)}, after 1000 in ${pc(1000)}.`;
    };
    const more = el('<button type="button">Longer</button>'), less = el('<button type="button">Shorter</button>');
    more.addEventListener("click", () => ((pat += "1"), draw()));
    less.addEventListener("click", () => ((pat = pat.slice(0, -1)), draw()));
    box.append(el(`<figcaption>The first bar shows the stick after one toss, the last one after ${D}. Dark is where the pattern has come. Press a coin to turn it over.</figcaption>`), row, cv, says);
    draw();
  },

  steps(box) {
    let n = 3;
    const all = X.words(6), W = 300;
    const [ring, c] = sheet(W, W, "The places on the circle"), [ball, d] = sheet(W, W, "The places on the sphere");
    const says = line();
    const draw = () => {
      const you = youOf(box), some = all.filter((w) => w.length <= n), r = Math.max(1.6, 6 - n * 0.7);
      c.clearRect(0, 0, W, W);
      c.strokeStyle = css("--rule");
      c.lineWidth = 2;
      c.beginPath();
      c.arc(W / 2, W / 2, 125, 0, 7);
      c.stroke();
      c.fillStyle = you;
      const places = new Set();
      for (const w of some) {
        const x = X.around(w), key = x.toFixed(9);
        if (places.has(key)) continue;
        places.add(key);
        c.beginPath();
        c.arc(W / 2 + 125 * Math.sin(2 * Math.PI * x), W / 2 - 125 * Math.cos(2 * Math.PI * x), r, 0, 7);
        c.fill();
      }
      globe(d, W, some.map((w) => [X.move(w, X.start), you]), r, 0.6);
      says.textContent = `At most ${n} ${n === 1 ? "step" : "steps"}: ${some.length} reduced words. They lead to ${places.size} places on the circle and to ${some.length} on the sphere.`;
    };
    const two = el('<div class="pair"></div>');
    two.append(ring, ball);
    box.append(el("<figcaption>From one point, with two turns and the turns back, in every order. On the left the turns of a circle, on the right two turns of a sphere about different axes.</figcaption>"), two, slider("Steps", 0, 6, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  words(box) {
    const all = X.words(6), W = 360, place = new Map(all.map((w) => [w, X.move(w, X.start)]));
    let mode = "", u = 0, view = 0.6, run = 0;
    const [tree, c] = sheet(W, W, "The tree of all words, up to six letters"), [ball, d] = sheet(W, W, "The points of one family on the sphere");
    const says = line();
    const dir = { a: [1, 0], A: [-1, 0], b: [0, -1], B: [0, 1] };
    const spot = (w) => {
      let x = W / 2, y = W / 2, l = W * 0.245;
      for (const s of w) (x += dir[s][0] * l), (y += dir[s][1] * l), (l *= 0.5);
      return [x, y];
    };
    const kin = (w) => `${{ a: "a", A: "a", b: "b", B: "b" }[w[0]] ?? ""}`;
    const twig = (w, colour, wide) => {
      const [x, y] = spot(w);
      if (w) {
        const [p, q] = spot(w.slice(0, -1));
        c.strokeStyle = colour;
        c.lineWidth = wide * Math.max(0.35, 1.25 - w.length * 0.2);
        c.beginPath();
        c.moveTo(p, q);
        c.lineTo(x, y);
        c.stroke();
      } else {
        c.fillStyle = colour;
        c.beginPath();
        c.arc(x, y, 6, 0, 7);
        c.fill();
      }
    };
    const draw = () => {
      const tone = tones(), pale = "#dfe3e7";
      c.clearRect(0, 0, W, W);
      // where each word goes: two of the four parts are used, and one of them is moved
      const goes = all.filter((w) => !mode || kin(w) === mode).map((w) => [mode && w[0] === X.back[mode] && u === 1 ? X.before(mode, w) : w, tone[w[0] ?? ""]]);
      for (const w of all) twig(w, pale, 3);
      for (const [w, t] of goes) twig(w, t, 4);
      const root = goes.find(([w]) => !w);
      if (root) twig("", root[1], 4);
      globe(d, W, [...all.filter((w) => !mode || w.length < 6).map((w) => [place.get(w), pale]), ...all.filter((w) => !mode || kin(w) === mode).map((w) => [mode && w[0] === X.back[mode] ? X.part(mode, u, place.get(w)) : place.get(w), tone[w[0] ?? ""]])], 2.6, view);
      const m = mode;
      says.innerHTML = inline(!m ? "Four parts, by the first letter, and the empty word in the middle." : u < 1 ? `The words that begin with $${m}$ and with $${m}^-$, half of all.` : `The part of $${m}$ stays. In front of the part of $${m}^-$ now stands ${m === "a" ? "an" : "a"} $${m}$, and the two together are everything.`);
    };
    const take = async (m) => {
      const me = ++run;
      mode = m;
      u = 0;
      draw();
      if (!m) return;
      await glide(1500, (v) => me === run && ((u = v), draw()));
      if (me === run) (u = 1), draw();
    };
    const two = el('<div class="pair"></div>'), key = el('<p class="key"></p>');
    for (const w of ["a", "A", "b", "B"]) key.append(el(`<span><i class="c-${w === w.toLowerCase() ? w : `${w.toLowerCase()}m`}"></i>${inline(`$${say(w)}\\dots$`)}</span>`));
    two.append(tree, ball);
    box.append(
      el(`<figcaption>Left: from the middle, each letter is a step, ${inline("$a$")} to the right, ${inline("$a^-$")} to the left, ${inline("$b$")} up, ${inline("$b^-$")} down. Right: where the words lead from one point of a sphere.</figcaption>`),
      key,
      two,
      says,
      buttons([["Take $a\\dots$ and $a^-\\dots$, and turn the second by $a$", () => take("a")], ["The same with $b$", () => take("b")], ["All words", () => take("")]]),
      slider("Look at the sphere from", 0, 6.28, 0.01, view, (v) => ((view = v), draw())),
    );
    draw();
  },
};

/** Points on a sphere, seen from the side and a little from above. Those behind are small. */
function globe(c, W, all, r, view) {
  const R = W * 0.43, cs = Math.cos(view), sn = Math.sin(view), ct = Math.cos(0.45), st = Math.sin(0.45);
  c.clearRect(0, 0, W, W);
  c.fillStyle = "#f4f6f8";
  c.beginPath();
  c.arc(W / 2, W / 2, R, 0, 7);
  c.fill();
  const seen = all.map(([[x, y, z], t]) => {
    const p = cs * x - sn * y, q = sn * x + cs * y;
    return [p, ct * z + st * q, st * z - ct * q, t];
  });
  for (const front of [false, true])
    for (const [x, y, z, t] of seen) {
      if (z >= 0 !== front) continue;
      c.globalAlpha = front ? 1 : 0.3;
      c.fillStyle = t;
      c.beginPath();
      c.arc(W / 2 + R * x, W / 2 - R * y, front ? r : r * 0.6, 0, 7);
      c.fill();
    }
  c.globalAlpha = 1;
}
