// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip, inline } from "../draw.js";
import * as X from "./math.js";

const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const says = (node, words) => (node.innerHTML = inline(words));
const quiet = (words) => el(`<p class="quiet">${inline(words)}</p>`);
const path = (pts) => pts.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");

/** The plane with its regions, and the chain. With `cover` each second ring is black, without it there is a disc. */
const plane = (box, cover) => {
    const svg = picture(box, "0 0 760 400", "The regions of the plane, and the chain of arrows"), words = line(), R = 27;
    let disc = 0, open = cover ? 1 : 0;
    const draw = () => {
      svg.replaceChildren();
      const last = 2 * open - 1, plate = S("g", {}, svg);
      for (let u = 24; u >= 1; u--) {
        const free = open ? u <= last && u % 2 : u > disc;
        S("circle", { cx: 170, cy: 195, r: (R * 1.2 * Math.sqrt(u)).toFixed(1), class: `spot__ring${free ? "" : " spot__ring--dark"}${u % 2 ? "" : " spot__ring--even"}` }, plate);
      }
      if (!open && disc % 1) {
        S("circle", { cx: 170, cy: 195, r: (R * 1.2 * Math.sqrt(disc)).toFixed(1), class: "spot__ring spot__ring--dark" }, plate);
      }
      const pts = open ? X.chain(0, { covered: true, to: last, fade: 0 }) : X.chain(disc), xs = pts.map((p) => p[0]), ys = pts.map((p) => p[1]);
      const box4 = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)], k = Math.min(75, 320 / (box4[1] - box4[0] || 1), 320 / (box4[3] - box4[2] || 1)), at = ([a, b]) => [555 + k * (a - (box4[0] + box4[1]) / 2), 195 - k * (b - (box4[2] + box4[3]) / 2)];
      S("path", { d: path(pts.map(at)), class: "spot__chain" }, svg);
      const [a, b] = [at(pts[0]), at(open ? pts.at(-1) : X.limit(disc))];
      S("path", { d: path([a, b]), class: "spot__sum" }, svg), S("circle", { cx: a[0], cy: a[1], r: 6, class: "spot__from" }, svg), S("circle", { cx: b[0], cy: b[1], r: 6, class: "spot__to" }, svg);
      text(svg, [170, 390], "spot__num", "what is free"), text(svg, [555, 390], "spot__num", "the chain");
      says(words, open ? X.ringWords(open) : X.spotWords(disc));
    };
    if (cover) box.append(words, quiet("How many regions are left open:"), buttons([1, 2, 3, 6, 10].map((k) => [`$${k}$`, () => ((open = k), draw())])));
    else box.append(words, slider("The disc, in half turns:", 0, 12, 0.1, 0, (v) => ((disc = v), draw())));
    box.append(el('<p class="quiet"><span class="spot__key"></span>from the beginning of the chain to its end, or to the place where the end goes</p>'));
    draw();
};

export const pieces = {
  last(box) {
    const svg = picture(box, "0 0 760 300", "The last terms of the sum, each compared with the last one"), words = line(), SHOWN = 24;
    let n = 10, kind = "same", kept = 1;
    const power = () => ({ two: 2, tenth: Math.max(1, n / 10), same: n, five: 5 * n })[kind];
    const draw = () => {
      svg.replaceChildren();
      const m = power(), t = X.terms(n, m), w = 700 / SHOWN;
      S("path", { d: "M30 262H730", class: "last__floor" }, svg);
      t.slice(0, SHOWN).forEach((v, j) => {
        const h = 230 * v, x = 730 - (j + 1) * w;
        S("rect", { x: x + 2, y: 262 - h, width: w - 4, height: Math.max(h, 0.5), class: `last__bar${j < kept ? " last__bar--kept" : ""}` }, svg);
      });
      text(svg, [730 - w / 2, 290], "last__num", n), text(svg, [730 - Math.min(n, SHOWN) * w + w / 2, 290], "last__num", Math.max(1, n - SHOWN + 1));
      says(words, X.lastWords(n, m, Math.min(kept, n)));
    };
    box.append(words, slider("How many of the last terms:", 1, 24, 1, 1, (v) => ((kept = v), draw())), quiet("The number of terms, $n$:"), choice([10, 30, 100, 1000].map((v) => [v, `$${v}$`]), 10, (v) => ((n = v), draw())), quiet("The power:"), choice([["two", "$2$"], ["tenth", "$\\frac n{10}$"], ["same", "$n$"], ["five", "$5n$"]], "same", (v) => ((kind = v), draw())));
    draw();
  },

  friends(box) {
    const svg = picture(box, "0 0 760 230", "The rounds after which all friends in a group have the same number of heads"), words = line(), x = (n) => 110 + 160 * Math.log10(n), ROWS = ["two", "three", "four"], END = 10000;
    let heads, met, n;
    const coin = () => (Math.random() < 0.5 ? 1 : 0);
    const draw = () => {
      svg.replaceChildren();
      ROWS.forEach((r, i) => {
        const y = 40 + 60 * i;
        S("path", { d: `M110 ${y}H750`, class: "friends__line" }, svg), text(svg, [50, y + 6], "friends__num", r);
        if (met[i].length) S("path", { d: met[i].map((k) => `M${x(k).toFixed(1)} ${y - 18}V${y + 18}`).join(""), class: "friends__mark" }, svg);
      });
      for (const k of [1, 10, 100, 1000, 10000]) S("path", { d: `M${x(k)} 184v10`, class: "friends__line" }, svg), text(svg, [Math.min(x(k), 722), 216], "friends__num", k);
      if (n) S("path", { d: `M${x(n)} 14V184`, class: "friends__now" }, svg);
      says(words, X.friendWords(n, met));
    };
    const start = () => ((heads = [2, 3, 4].map(X.wait)), (met = [[], [], []]), (n = 0));
    const go = (k) => {
      if (n >= END) return says(words, "Ten thousand rounds. Let other friends begin.");
      for (const to = Math.min(END, k(n)); n < to; ) n++, heads.forEach((h, i) => X.round(h, coin) && met[i].push(n));
      draw();
    };
    box.append(words, buttons([["One round", () => go((v) => v + 1)], ["Ten times as many", () => go((v) => Math.max(10, 10 * v))], ["Other friends", () => (start(), draw())]]));
    start(), draw();
  },

  money(box) {
    const svg = picture(box, "0 0 760 330", "Above the people, below the money, by the number of heads"), words = line();
    let n = 100, share = 50;
    const draw = () => {
      svg.replaceChildren();
      const k = Math.ceil((n * share) / 100), A = X.people(n), B = X.money(n), top = Math.max(...A, ...B), w = 680 / (n + 1), x = (i) => 40 + w * i;
      const hill = (a, base, cls) => {
        const y = (i) => base - (120 * a[i]) / top, bars = (from) => `M${x(from).toFixed(2)} ${base}${a.slice(from).map((_, i) => `V${y(from + i).toFixed(2)}H${x(from + i + 1).toFixed(2)}`).join("")}V${base}Z`;
        S("path", { d: bars(0), class: cls }, svg), S("path", { d: bars(k), class: `${cls} money__chosen` }, svg);
      };
      hill(A, 145, "money__people"), hill(B, 290, "money__gold");
      S("path", { d: "M40 145H720M40 290H720", class: "money__floor" }, svg), S("path", { d: `M${x(k)} 14V290`, class: "money__cut" }, svg);
      text(svg, [90, 40], "money__num", "people"), text(svg, [90, 185], "money__num", "money");
      for (const q of [0, 0.5, 1]) text(svg, [x(q * n) + w / 2, 318], "money__num", Math.round(q * n));
      says(words, `At least $${share}$ per cent heads: that means at least $${k}$. ${X.moneyWords(n, k)}`);
    };
    box.append(words, slider("The border, in per cent of heads:", 0, 100, 1, 50, (v) => ((share = v), draw())), quiet("The number of rounds:"), choice([10, 100, 1000].map((v) => [v, `$${v}$`]), 100, (v) => ((n = v), draw())));
    draw();
  },

  spot(box) {
    plane(box, false);
  },

  rings(box) {
    plane(box, true);
  },

  duck(box) {
    const svg = picture(box, "0 0 760 420", "The lake behind the duck, seen from above"), words = line(), D = [716, 210], U = 62;
    let place = [330, 110], V = 0.5, rings = false;
    S("path", { d: `M${D}L0 ${(210 - 716 * Math.tan(X.EDGE)).toFixed(1)}V${(210 + 716 * Math.tan(X.EDGE)).toFixed(1)}Z`, class: "duck__wedge" }, svg);
    for (let n = 1; n < 14; n++) S("path", { d: path(X.crest(n).map(([a, b]) => [D[0] - U * a, D[1] - U * b])), class: "duck__crest" }, svg);
    const circles = S("g", {}, svg), back = S("g", {}, svg);
    S("path", { d: "M736 210q-14 -13 -34 0q20 13 34 0M736 210l12 0", class: "duck__duck" }, svg);
    const hand = grip(svg, { label: () => "Your place on the lake", cls: "duck__grip", step: 8, at: () => place, to: ([x, y]) => {
      (place = [Math.min(690, Math.max(20, x)), Math.min(405, Math.max(15, y))]), draw();
    } });
    // Very near to the middle line or to the border the place itself jumps onto the line.
    const near = ([x, y]) => {
      const seen = Math.atan2(Math.abs(y - D[1]), D[0] - x);
      return seen < 0.004 ? 0 : Math.abs(seen - X.EDGE) < 0.004 ? X.EDGE : seen;
    };
    const onto = ([x, y]) => [x, D[1] + (y < D[1] ? -1 : 1) * (D[0] - x) * Math.tan(near([x, y]))];
    const draw = () => {
      circles.replaceChildren(), back.replaceChildren();
      if (rings) for (let d = 100; d <= 900; d += 100) S("circle", { cx: D[0] - 0.75 * d, cy: D[1], r: d / 4, class: "duck__circle" }, circles);
      place = onto(place);
      const [x, y] = place, beta = near(place), side = y < D[1] ? -1 : 1;
      for (const th of X.waves(beta)) {
        const a = Math.PI / 2 - th, dx = 46 * Math.cos(a), dy = 46 * Math.sin(a) * -side;
        S("path", { d: `M${x - dx} ${y - dy}L${x + dx} ${y + dy}`, class: "duck__here" }, back);
      }
      hand.draw(), says(words, X.duckWords(beta, V));
    };
    const go = (p) => () => ((place = p), draw());
    const show = el('<div class="duck__show"></div>');
    show.append(choice([[false, "the waves"], [true, "the circles too"]], false, (v) => ((rings = v), draw())));
    box.append(words, quiet("How fast it swims, in metres per second:"), choice([[0.5, "a duck, $0.5$"], [1, "a swan, $1$"], [4, "a barge, $4$"]], 0.5, (v) => ((V = v), draw())), quiet("Go to a place:"), buttons([["inside", go([330, 110])], ["on the border", go([316, 210 - 400 * Math.tan(X.EDGE)])], ["exactly behind", go([330, 210])], ["outside", go([420, 60])]]), show);
    draw();
  },

  planet(box) {
    const svg = picture(box, "0 0 760 360", "The greatest light of the star from each place on, on a scale of powers of ten"), words = line(), x = (l) => 70 + (670 * l) / X.TOP, y = (v) => 20 + (290 * Math.min(14, -Math.log10(Math.max(v, 1e-14)))) / 14;
    let kind = "clear", at = 200;
    const draw = () => {
      svg.replaceChildren();
      for (const e of [0, 5, 10]) S("path", { d: `M70 ${y(10 ** -e)}H740`, class: "planet__grid" }, svg), text(svg, [38, y(10 ** -e) + 6], "planet__num", e ? `10${e === 5 ? "⁻⁵" : "⁻¹⁰"}` : "1");
      for (const l of [0, 200, 400, 600]) text(svg, [x(l), 346], "planet__num", l);
      S("path", { d: path(X.light(kind).map((v, l) => [x(l), y(v)])), class: "planet__star" }, svg);
      S("path", { d: `M${x(at)} ${y(X.PLANET)}V318`, class: "planet__stem" }, svg);
      S("circle", { cx: x(at), cy: y(X.PLANET), r: 9, class: `planet__dot${X.light(kind)[at] < X.PLANET ? " planet__dot--seen" : ""}` }, svg);
      const f = Array.from({ length: 81 }, (_, i) => -1 + i / 40), g = S("g", {}, svg);
      S("path", { d: `M600 66${path(f.map((t) => [660 + 60 * t, 66 - 26 * X.openings[kind].f(t)])).replace("M", "L")}L720 66${path([...f].reverse().map((t) => [660 + 60 * t, 66 + 26 * X.openings[kind].f(t)])).replace("M", "L")}Z`, class: "planet__hole" }, g);
      text(svg, [660, 30], "planet__num", "the hole");
      says(words, X.planetWords(kind, at));
    };
    box.append(words, slider("The place of the planet, $\\lambda$:", 5, X.TOP, 1, 200, (v) => ((at = v), draw())), quiet("The opening, $f(x)$:"), choice(Object.entries(X.openings).map(([k, o]) => [k, o.name]), "clear", (v) => ((kind = v), draw())));
    draw();
  },

  shell(box) {
    const svg = picture(box, "0 0 760 270", "How far from the middle the points are"), words = line();
    let n = 2, all = [];
    const draw = () => {
      svg.replaceChildren();
      const end = Math.max(5, Math.sqrt(n) + 5, ...all), x = (r) => 40 + (680 * r) / end, W = Array.from({ length: 341 }, (_, i) => [(end * i) / 340, X.weight(n, (end * i) / 340)]), top = Math.max(...W.map((w) => w[1]));
      S("path", { d: `M40 200${path(W.map(([r, w]) => [x(r), 200 - (165 * w) / top])).replace("M", "L")}L720 200Z`, class: "shell__hill" }, svg);
      if (all.length) S("path", { d: all.map((r) => `M${x(Math.min(r, end)).toFixed(1)} 206v20`).join(""), class: "shell__points" }, svg);
      S("path", { d: "M40 200H720", class: "shell__floor" }, svg), S("circle", { cx: 40, cy: 200, r: 7, class: "shell__middle" }, svg);
      const s = Math.sqrt(n);
      text(svg, [44, 256], "shell__num", "0"), S("path", { d: `M${x(s)} 200v32`, class: "shell__root" }, svg), text(svg, [x(s), 256], "shell__num", `√${n}`);
      says(words, X.shellWords(n, all));
    };
    box.append(words, buttons([["Throw $100$ points", () => (all.length >= 1000 ? says(words, "A thousand points. Choose another number of dimensions.") : ((all = all.concat(Array.from({ length: 100 }, () => X.distance(n, Math.random)))), draw()))], ["Take them away", () => ((all = []), draw())]]), quiet("The number of dimensions:"), choice([1, 2, 3, 10, 100, 1000].map((v) => [v, `$${v}$`]), 2, (v) => ((n = v), (all = []), draw())));
    draw();
  },
};
