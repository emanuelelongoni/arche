// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, press, grip, num } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
const range = (n) => Array.from({ length: n }, (_, i) => i);
const list = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a[a.length - 1]}`);
const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
const path = (points) => `M${points.map((p) => p.map((x) => x.toFixed(1)).join(" ")).join("L")}Z`;
const within = (w, h, m = 14) => ([x, y]) => [clamp(x, m, w - m), clamp(y, m, h - m)];
/** The line dot(n, x) = d as far as the picture goes. */
const across = (parent, p, n, cls) => S("line", { x1: p[0] - n[1] * 900, y1: p[1] + n[0] * 900, x2: p[0] + n[1] * 900, y2: p[1] - n[0] * 900, class: cls }, parent);

export const pieces = {
  times(box) {
    const who = ["Ada", "Ben", "Cleo", "Dora", "Emil"], long = [2.5, 1.5, 3.5, 1, 2], from = [9.5, 12.5, 13.5, 16, 10.5];
    const svg = picture(box, "0 0 640 330", "Five visits on one day"), says = line();
    svg.removeAttribute("role");
    const px = (h) => 90 + (h - 9) * 58;
    for (const h of range(10)) (S("line", { x1: px(9 + h), x2: px(9 + h), y1: 20, y2: 290, class: "axis" }, svg), text(svg, px(9 + h) - (h ? 9 : 5), 318, "small fd-hour", 9 + h));
    const all = S("rect", { y: 20, height: 270, class: "fd-gold" }, svg);
    const bars = who.map((n, i) => (text(svg, 6, 62 + i * 52, "fd-name", n), S("rect", { y: 40 + i * 52, height: 30, rx: 15, class: "fd-bar" }, svg)));
    const visits = () => from.map((a, i) => [a, a + long[i]]);
    const grips = who.map((n, i) => grip(svg, { label: () => `${n}, from ${num(from[i], 2)} to ${num(from[i] + long[i], 2)}`, cls: "", step: 14.5, at: () => [px(from[i] + long[i] / 2), 55 + i * 52], to: ([x]) => ((from[i] = clamp(Math.round(((x - 90) / 58 + 9 - long[i] / 2) * 4) / 4, 9, 18 - long[i])), draw()) }));
    const clock = (h) => `${Math.floor(h)}:${String(Math.round((h % 1) * 60)).padStart(2, "0")}`;
    const draw = () => {
      const v = visits(), m = X.moment(v), miss = X.some(range(5), 2).filter(([i, j]) => !X.meet(v[i], v[j]));
      bars.forEach((b, i) => (b.setAttribute("x", px(v[i][0])), b.setAttribute("width", long[i] * 58)));
      all.setAttribute("x", m ? px(m[0]) - 1.5 : 0);
      all.setAttribute("width", m ? (m[1] - m[0]) * 58 + 3 : 0);
      grips.forEach((g) => g.draw());
      says.textContent = m ? `All ten pairs meet. ${m[0] < m[1] ? `From ${clock(m[0])} to ${clock(m[1])}` : `At ${clock(m[0])}`} all five are there.` : `${10 - miss.length} of 10 pairs meet. ${miss.slice(0, 2).map(([i, j]) => `${who[i]} and ${who[j]}`).join(", ")}${miss.length > 2 ? " and others" : ""} do not.`;
    };
    box.append(says);
    draw();
  },

  cover(box) {
    const U = 95, keep = within(640, 420), crumbs = [[210, 150], [330, 120], [420, 190], [380, 300], [250, 310]];
    let coin = [120, 330], show = "coin";
    const svg = picture(box, "0 0 640 420", "Five crumbs and a coin"), says = line();
    svg.removeAttribute("role");
    const under = S("g", {}, svg), own = S("circle", { r: U, class: "fd-coin" }, svg);
    const grips = crumbs.map((_, i) => grip(svg, { label: () => `Crumb ${i + 1}`, cls: "fd-crumb", step: 8, at: () => crumbs[i], to: (p) => ((crumbs[i] = keep(p)), draw()) }));
    const mid = grip(svg, { label: () => "The centre of the coin", cls: "", step: 8, at: () => coin, to: (p) => ((coin = keep(p)), draw()) });
    const draw = () => {
      const pairs = X.covered(crumbs, 2, U), triples = X.covered(crumbs, 3, U), on = crumbs.filter((p) => X.dist(p, coin) <= U).length;
      under.replaceChildren();
      if (show === "wishes") crumbs.forEach(([cx, cy]) => S("circle", { cx, cy, r: U, class: "fd-wish" }, under));
      own.setAttribute("cx", coin[0]);
      own.setAttribute("cy", coin[1]);
      for (const g of [...grips, mid]) g.draw();
      says.textContent = `The coin covers ${on} of 5. Some place of the coin exists for ${pairs} of the 10 pairs, for ${triples} of the 10 groups of three, and ${X.coin(crumbs).r <= U + 1e-9 ? "for all five" : "not for all five"}.`;
    };
    const set = (name) => {
      const at = { near: [[270, 160], [360, 170], [385, 250], [320, 290], [255, 235]], corners: [[320, 100], [414, 263], [226, 263], [320, 209], [345, 225]] }[name];
      at.forEach((p, i) => (crumbs[i] = p));
      draw();
    };
    box.append(says, choice([["coin", "The coin alone"], ["wishes", "The wishes of the crumbs"]], show, (v) => ((show = v), draw())), buttons([["Push them together", () => set("near")], ["All pairs, not all", () => set("corners")]]));
    draw();
  },

  four(box) {
    const p = [[130, 330], [520, 300], [250, 70], [440, 110]], keep = within(640, 420, 30);
    const svg = picture(box, "0 0 640 420", "Four points and the place where their two camps meet"), says = line();
    svg.removeAttribute("role");
    const under = S("g", {}, svg);
    const grips = p.map((_, i) => grip(svg, { label: () => `Point ${i + 1}`, cls: "", step: 10, at: () => p[i], to: (q) => ((p[i] = keep(q)), draw()) }));
    const draw = () => {
      const c = X.camps(p);
      under.replaceChildren();
      if (c) for (const camp of [c.plus, c.minus]) S("path", { d: path(camp.map((i) => p[i])), class: camp.length > 2 ? "fd-area" : "fd-segment" }, under);
      if (c) S("circle", { cx: c.point[0], cy: c.point[1], r: 22, class: "fd-gold" }, under);
      grips.forEach((g, i) => (g.draw(), text(under, p[i][0] - 10, p[i][1] + (p[i][1] > 210 ? 42 : -26), "fd-label", `p${"₁₂₃₄"[i]}`)));
      const name = (i) => `p${"₁₂₃₄"[i]}`, sets = (camp) => list(range(4).filter((i) => !camp.includes(i)).map((i) => `C${"₁₂₃₄"[i]}`));
      const [a, b] = !c ? [] : c.plus.length <= c.minus.length ? [c.plus, c.minus] : [c.minus, c.plus];
      says.textContent = !c ? "The four points lie on one line." : a.length === 1 && b.length === 3 ? `${name(a[0])} lies in the triangle ${b.map(name).join("")}. The triangle is in C${"₁₂₃₄"[a[0]]}, and the point is in the other three sets.` : a.length + b.length < 4 ? `Three of the points lie on one line, and ${name(a[0])} lies between ${list(b.map(name))}.` : `The segment ${a.map(name).join("")} lies in ${sets(a)}, the segment ${b.map(name).join("")} in ${sets(b)}. They cross in a point of all four.`;
    };
    box.append(says);
    draw();
  },

  holds(box) {
    const p = [[320, 95], [445, 285], [195, 290], [400, 170], [330, 215], [250, 200]], keep = within(640, 420, 90);
    const svg = picture(box, "0 0 640 420", "Six crumbs and the smallest coin that covers them"), says = line();
    svg.removeAttribute("role");
    const under = S("g", {}, svg);
    const grips = p.map((_, i) => grip(svg, { label: () => `Crumb ${i + 1}`, cls: "fd-crumb", step: 8, at: () => p[i], to: (q) => ((p[i] = keep(q)), draw()) }));
    const draw = () => {
      const c = X.coin(p);
      under.replaceChildren();
      S("circle", { cx: c.c[0], cy: c.c[1], r: c.r, class: "fd-coin" }, under);
      S("path", { d: path(c.hold.map((i) => p[i])), class: c.hold.length > 2 ? "fd-area" : "fd-segment" }, under);
      for (const i of c.hold) S("circle", { cx: p[i][0], cy: p[i][1], r: 23, class: "fd-gold" }, under);
      S("circle", { cx: c.c[0], cy: c.c[1], r: 5, class: "fd-dot" }, under);
      grips.forEach((g) => g.draw());
      says.textContent = `${c.hold.length === 2 ? "Two crumbs hold the coin, at opposite ends." : "Three crumbs hold the coin."} The centre is their mix with the weights ${list(c.w.map((w) => num(w, 2)))}.`;
    };
    box.append(says);
    draw();
  },

  walls(box) {
    const W = 640, H = 420, start = [{ disc: [225, 235], r: 100 }, { corners: [[230, 90], [430, 120], [300, 285]] }, { corners: [[275, 190], [450, 165], [475, 300], [300, 325]] }, { corners: [[180, 310], [440, 180]] }];
    let shapes = start.map((s) => X.moved(s, [0, 0]));
    const svg = picture(box, `0 0 ${W} ${H}`, "Four convex shapes, and the smallest coin that touches all of them"), says = line();
    svg.removeAttribute("role");
    const under = S("g", {}, svg), names = ["the disc", "the triangle", "the quadrilateral", "the rod"];
    const middle = (s) => s.disc ?? X.mix(s.corners, s.corners.map(() => 1 / s.corners.length));
    const grips = names.map((n, i) => grip(svg, { label: () => `Move ${n}`, cls: "", step: 10, at: () => middle(shapes[i]), to: (q) => ((shapes[i] = X.moved(shapes[i], X.sub(within(W, H, 40)(q), middle(shapes[i])))), draw()) }));
    const draw = () => {
      const t = X.touch(shapes, [W, H]);
      under.replaceChildren();
      shapes.forEach((s, i) => (s.disc ? S("circle", { cx: s.disc[0], cy: s.disc[1], r: s.r, class: "fd-shape" }, under) : S("path", { d: path(s.corners), class: `fd-shape${s.corners.length < 3 ? " rod" : ""}` }, under)));
      if (t.r) {
        S("circle", { cx: t.c[0], cy: t.c[1], r: t.r, class: "fd-coin gold" }, under);
        for (const i of t.hold) (across(under, t.points[i], X.sub(t.points[i], t.c).map((x) => x / t.r), "fd-wall"), S("circle", { cx: t.points[i][0], cy: t.points[i][1], r: 6, class: "fd-dot" }, under));
      } else S("circle", { cx: t.c[0], cy: t.c[1], r: 11, class: "fd-gold" }, under);
      grips.forEach((g) => g.draw());
      says.textContent = !t.r ? "All four share a point. It is marked, and that is the whole proof." : `No common point. The walls stand before ${list(t.hold.map((i) => names[i]))}. Weights: ${list(t.w.map((w) => num(w, 2)))}.`;
    };
    const set = (by) => ((shapes = start.map((s, i) => X.moved(s, by[i]))), draw());
    box.append(says, buttons([["Together", () => set([[0, 0], [0, 0], [0, 0], [0, 0]])], ["Three in the way", () => set([[-70, 60], [-10, -90], [60, 60], [0, 0]])]]));
    draw();
  },

  gates(box) {
    const rows = { one: [[-3, -1.6, -0.2], [-2, -0.8, 0.6], [-1, -0.7, 0.5], [1, 0.1, 1.2], [2.5, 1, 2.4]], none: [[-3, -1.6, -0.2], [-2, 0.2, 1.6], [-1, -1.5, -0.3], [1, 0.4, 1.6], [2.5, 0.2, 1.6]] };
    let row = "one", t = [-0.3, 1.2];
    const svg = picture(box, "0 0 900 400", "Left: gates and a straight track. Right: the same track as a point."), says = line();
    svg.removeAttribute("role");
    const px = (x) => 215 + x * 62, py = (y) => 210 - y * 55, qx = (m) => 680 + m * 170, qy = (k) => 200 - k * 95;
    const LEFT = [[0, 0], [430, 0], [430, 400], [0, 400]], BOX = [[-1.25, -2.05], [1.25, -2.05], [1.25, 2.05], [-1.25, 2.05]];
    const left = S("g", {}, svg), right = S("g", {}, svg);
    const g = grip(svg, { label: () => `The track with slope ${num(t[0], 2)} and height ${num(t[1], 2)}`, cls: "", step: 8, at: () => [qx(t[0]), qy(t[1])], to: ([x, y]) => ((t = [clamp((x - 680) / 170, -1.2, 1.2), clamp((200 - y) / 95, -1.95, 1.95)]), draw()) });
    const draw = () => {
      const gates = rows[row], open = gates.map((x) => X.through(x, t)), n = open.filter(Boolean).length, common = X.tracks(gates, BOX);
      left.replaceChildren();
      right.replaceChildren();
      const seen = X.clip(X.clip([[px(-3.4), py(-3.4 * t[0] + t[1])], [px(3.4), py(3.4 * t[0] + t[1])]], [0, 1], 4), [0, -1], -396);
      gates.forEach(([x, a, b], i) => {
        S("line", { x1: px(x), x2: px(x), y1: 8, y2: 392, class: "axis" }, left);
        S("line", { x1: px(x), x2: px(x), y1: py(a), y2: py(b), class: `fd-gate${open[i] ? " on" : ""}` }, left);
        text(left, px(x) - 5, 392, "small", i + 1);
      });
      if (seen.length > 1) S("line", { x1: seen[0][0], y1: seen[0][1], x2: seen[1][0], y2: seen[1][1], class: "fd-track" }, left);
      const map = (poly) => path(poly.map(([m, k]) => [qx(m), qy(k)]));
      S("path", { d: map(BOX), class: "fd-frame" }, right);
      gates.forEach((x, i) => S("path", { d: map(X.tracks([x], BOX)), class: `fd-strip${open[i] ? " on" : ""}` }, right));
      if (common.length > 2) S("path", { d: map(common), class: "fd-gold" }, right);
      g.draw();
      const bad = common.length ? null : X.some(range(5), 3).find((h) => !X.tracks(h.map((i) => gates[i]), [[-99, -99], [99, -99], [99, 99], [-99, 99]]).length);
      says.textContent = n === 5 ? "The track goes through all five gates." : `The track goes through ${n} of 5 gates.${bad ? ` No track goes through the gates ${list(bad.map((i) => i + 1))}, so none goes through all.` : " There is one through all: look for the place that lies in five strips."}`;
    };
    box.append(says, choice([["one", "A row with a track"], ["none", "A row without one"]], row, (v) => ((row = v), draw())));
    draw();
  },

  gallery(box) {
    let which = "star", at, show = "room";
    const first = { star: [175, 280], wheel: [320, 210] }, BOX = [[0, 0], [640, 0], [640, 420], [0, 420]];
    const svg = picture(box, "0 0 640 420", "A room with a picture in the middle of each wall"), says = line();
    svg.removeAttribute("role");
    const under = S("g", {}, svg), g = grip(svg, { label: () => "The visitor", cls: "", step: 8, at: () => at, to: (p) => X.inRoom(X.rooms[which], p) && ((at = p), draw()) });
    const draw = () => {
      const room = X.rooms[which], all = X.pictures(room), on = all.map((p) => X.sees(room, at, p)), n = on.filter(Boolean).length, h = X.heart(room, BOX);
      under.replaceChildren();
      S("path", { d: path(room), class: "fd-room" }, under);
      if (show === "inner") {
        if (h.length) S("path", { d: path(h), class: "fd-gold" }, under);
        for (const [p, q] of X.walls(room)) across(under, p, [(p[1] - q[1]) / X.dist(p, q), (q[0] - p[0]) / X.dist(p, q)], "fd-long");
      }
      all.forEach((p, i) => {
        if (on[i]) S("line", { x1: at[0], y1: at[1], x2: p[0], y2: p[1], class: "fd-sight" }, under);
        S("rect", { x: p[0] - 9, y: p[1] - 9, width: 18, height: 18, class: `fd-picture${on[i] ? " on" : ""}` }, under);
      });
      g.draw();
      says.textContent = n === all.length ? `You see all ${n} pictures, and every point of the room.` : `You see ${n} of ${all.length} pictures.${show === "inner" ? (h.length ? " In the gold field one is on the inner side of every wall." : " No place is on the inner side of every wall.") : ""}`;
    };
    const go = (v) => ((which = v), (at = first[v]), draw());
    box.append(says, choice([["star", "First room"], ["wheel", "Second room"]], which, go), choice([["room", "The room"], ["inner", "The lines of the walls"]], show, (v) => ((show = v), draw())));
    go(which);
  },

  middle(box) {
    const crowds = {
      cloud: [[110, 90], [160, 210], [190, 330], [230, 150], [260, 260], [300, 90], [320, 350], [340, 200], [380, 290], [400, 130], [440, 230], [470, 340], [500, 100], [540, 210], [560, 300]],
      groups: [[320, 60], [300, 72], [340, 72], [308, 92], [332, 92], [110, 350], [90, 362], [130, 362], [98, 338], [122, 338], [530, 350], [510, 362], [550, 362], [518, 338], [542, 338]],
      trap: [[170, 90], [186, 98], [202, 106], [178, 112], [194, 120], [210, 128], [186, 134], [470, 240], [486, 248], [502, 256], [478, 262], [494, 270], [510, 278], [486, 284], [206, 288]],
    };
    let which = "cloud", at = [150, 120];
    const svg = picture(box, "0 0 640 420", "Fifteen points, and a line through the point that you move"), says = line(), keep = within(640, 420);
    svg.removeAttribute("role");
    const under = S("g", {}, svg), g = grip(svg, { label: () => "Your point", cls: "", step: 8, at: () => at, to: (p) => ((at = keep(p)), draw()) });
    const draw = () => {
      const crowd = crowds[which], d = X.depth(crowd, at), u = [Math.cos(d.angle), Math.sin(d.angle)];
      under.replaceChildren();
      S("path", { d: path([[-1, 0], [-1, 1], [1, 1], [1, 0]].map(([a, b]) => X.add(X.add(at, [-u[1], u[0]], a * 900), u, b * 900))), class: "fd-side" }, under);
      across(under, at, u, "fd-track");
      crowd.forEach((p) => S("circle", { cx: p[0], cy: p[1], r: 8, class: X.dot(X.sub(p, at), u) >= -1e-7 ? "fd-gold" : "fd-dot" }, under));
      g.draw();
      says.textContent = `In the worst position the line has only ${d.n} of 15 on one side. ${d.n >= 7 ? "That is as good as a median." : d.n >= 5 ? "That is a third or more." : "A third would be 5."}`;
    };
    box.append(says, choice([["cloud", "A cloud"], ["groups", "Three groups"], ["trap", "Two groups and one alone"]], which, (v) => ((which = v), draw())));
    draw();
  },

  grid(box) {
    let on = [];
    const svg = picture(box, "0 0 560 420", "Whole points to mark"), says = line();
    svg.removeAttribute("role");
    const at = ([x, y]) => [45 + x * 78, 375 - y * 82], same = (p) => ([x, y]) => x === p[0] && y === p[1];
    const under = S("g", {}, svg), dots = range(5).flatMap((y) => range(7).map((x) => {
      const p = [x, y], g = S("g", {}, svg), [cx, cy] = at(p);
      S("circle", { cx, cy, r: 30, class: "fd-far" }, g);
      const dot = S("circle", { cx, cy, r: 8 }, g);
      press(g, `Point ${x}, ${y}`, () => ((on = on.some(same(p)) ? on.filter((q) => !same(p)(q)) : [...on, p]), draw()));
      return { p, g, dot };
    }));
    const draw = () => {
      const bad = X.whole(on);
      under.replaceChildren();
      for (const [p, q] of bad) {
        const [a, b] = [at(p), at(q)], m = X.mix([a, b], [0.5, 0.5]);
        S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "fd-track" }, under);
        S("circle", { cx: m[0], cy: m[1], r: 17, class: "fd-gold" }, under);
      }
      for (const { p, g, dot } of dots) {
        const is = on.some(same(p));
        dot.setAttribute("class", is ? "fd-mine" : "fd-quiet");
        dot.setAttribute("r", is ? 13 : 6);
        g.setAttribute("aria-pressed", is);
      }
      says.textContent = !on.length ? "No point is marked yet." : bad.length ? `${on.length} points, but the middle of (${bad[0][0].join(", ")}) and (${bad[0][1].join(", ")}) is a whole point.` : `${on.length} ${on.length === 1 ? "point" : "points"}, and no middle is a whole point.`;
    };
    box.append(says, buttons([["Begin again", () => ((on = []), draw())]]));
    draw();
  },
};
