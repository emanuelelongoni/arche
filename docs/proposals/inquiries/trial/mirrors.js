// The sheet: "What can be done to the plane without changing any distance?" One sheet of paper, and nothing but creases.
import { el, foot, glide, inline, ledger, md, say } from "./kit.js";

const NS = "http://www.w3.org/2000/svg";
const R = Math.PI / 180;
/** A map of the plane, as [a, b, c, d, e, f]: (x, y) goes to (ax + cy + e, bx + dy + f). */
const at = ([a, b, c, d, e, f], [x, y]) => [a * x + c * y + e, b * x + d * y + f];
/** First `n`, then `m`. */
const after = (m, n) => [m[0] * n[0] + m[2] * n[1], m[1] * n[0] + m[3] * n[1], m[0] * n[2] + m[2] * n[3], m[1] * n[2] + m[3] * n[3], ...at(m, [n[4], n[5]])];
const turn = (t, [x, y] = [0, 0]) => {
  const c = Math.cos(t), s = Math.sin(t);
  return [c, s, -s, c, x - c * x + s * y, y - s * x - c * y];
};
const shift = (x, y) => [1, 0, 0, 1, x, y];
/** A mirror is a point and an angle. `u` from 0 to 1 is how far the paper has come round. */
const flip = ({ x, y, t }, u = 1) => {
  const nx = -Math.sin(t), ny = Math.cos(t), k = 2 * u, d = nx * x + ny * y;
  return [1 - k * nx * nx, -k * nx * ny, -k * nx * ny, 1 - k * ny * ny, k * d * nx, k * d * ny];
};
const between = (p, q) => ({ x: (p[0] + q[0]) / 2, y: (p[1] + q[1]) / 2, t: Math.atan2(q[1] - p[1], q[0] - p[0]) + Math.PI / 2 });
const cross = (l, m) => {
  const s = Math.sin(m.t - l.t), k = ((m.x - l.x) * Math.sin(m.t) - (m.y - l.y) * Math.cos(m.t)) / s;
  return [l.x + k * Math.cos(l.t), l.y + k * Math.sin(l.t)];
};
const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
const off = (p, l) => (p[0] - l.x) * -Math.sin(l.t) + (p[1] - l.y) * Math.cos(l.t);
const swing = (l, t, c) => {
  const [x, y] = at(turn(t, c), [l.x, l.y]);
  return { x, y, t: l.t + t };
};

const A = [-78, 44], B = [84, 14], C = [-22, -78], D = [-4, -4];
const CORNERS = { A, B, C };
const FACETS = [[A, B, D], [B, C, D], [C, A, D]];

export function mirrors(page) {
  const found = ledger("mirrors", [
    ["three", "How many mirrors lay a shape on an equal one?", "At most three. The mirror for a new corner goes through every corner that is already in place."],
    ["parity", "When is it an even number?", "Exactly when both shapes show the same side of the paper. Then none or two mirrors are enough. Otherwise it is one or three."],
    ["two", "What do two mirrors make?", "If they cross at the angle $\\theta$, a turn by $2\\theta$ about the crossing. If they are parallel at the distance $d$, a shift by $2d$. The pair may be turned about its crossing, and the map stays the same."],
    ["glide", "What do three mirrors make?", "A single mirror, or a mirror and a shift along it, which is called a *glide*."],
    ["again", "And if two mirrors may be used again and again?", "One gets finitely many pictures exactly if $\\theta$ is a fraction of a full turn. Every finite group of motions is made of the turns by the parts of a full turn about one point, alone or with mirrors through this point."],
  ]);
  const root = el(`<article class="sheet">
    <section class="sheet__paper">
      <div class="sheet__stand"><svg class="sheet__svg" role="application" aria-label="A sheet of paper with a shape to be laid on another"></svg><nav class="sheet__nav" aria-label="Questions"></nav></div>
      <div class="sheet__words">
        <h1>Nothing but mirrors</h1>
        <p class="sheet__q">What can be done to the plane without changing any distance?</p>
        <div class="sheet__step" aria-live="polite"></div>
      </div>
    </section></article>`);
  page.append(root);
  root.append(found.box);
  root.append(
    foot({
      found: {
        title: "The whole answer",
        text: `**Theorem.** A map of the plane to itself that keeps all distances is a shift, a turn, a mirror or a glide, or it moves nothing.

*Proof.* Take a triangle $ABC$ and its image. At most three mirrors lay the one on the other, corner by corner. A point is known by its distances from three corners that are not on a line: two places with the same three distances would put all three corners on the mirror between them. So the map and the mirrors do the same everywhere. No mirror moves nothing, one is a mirror, two make a turn or a shift, and three make a mirror or a glide. $\\blacksquare$

Nobody asked that lines go to lines. That comes for free: each mirror does it.`,
      },
      readings: [
        ["dev.geo.motions.isometry.seven-trees", "Which maps keep distances?", "the same in every dimension, with an inner product in place of the paper: $n + 1$ mirrors for $n$ dimensions"],
        ["dev.geo.motions.centre.impossible-brooch", "Which groups can a figure in the plane have?", "why a brooch cannot have two centres, and all finite groups of motions"],
        ["dev.geo.motions.right-angle.squared-paper", "What does the right angle prove?", "what the crease does at right angles, and a triangle that squared paper refuses"],
        ["dev.geo.motions.solids.three-pentagons", "Which regular solids are there?", "mirrors in space, and why there are five"],
      ],
      alone: `Put a third mirror into the picture, so that the three make a triangle, and use them again and again. For which triangles do the pictures cover the plane without lying on one another? Begin with three equal angles. [All three assignments of this inquiry](Q:plane-motions#alone)`,
      near: [
        ["affine", "Points without an origin", "Give up distances and keep only averages. Three points still decide everything."],
        ["cycles", "The shape of a permutation", "There an exchange of two things plays the part of a mirror, and even and odd are kept apart in the same way."],
      ],
    }),
  );

  const svg = root.querySelector("svg"), step = root.querySelector(".sheet__step"), nav = root.querySelector("nav.sheet__nav"), paper = root.querySelector(".sheet__paper");
  const make = (tag, attrs, to = svg) => {
    const e = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
    to.append(e);
    return e;
  };
  let view = { w: 900, h: 640, narrow: false };
  const fit = () => {
    const r = svg.getBoundingClientRect();
    if (!r.width) return;
    const narrow = innerWidth < 900;
    const k = narrow ? Math.min(r.width / 620, r.height / 560) : Math.min((r.width * 0.64) / 800, r.height / 660);
    const ox = narrow ? r.width / 2 : r.width * 0.675;
    svg.setAttribute("viewBox", `${-ox / k} ${-r.height / 2 / k} ${r.width / k} ${r.height / k}`);
    view = { k, narrow };
  };
  const where = (e) => {
    const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse());
    return [p.x, p.y];
  };
  const figure = (m, cls = "", letters = "") => {
    const back = m[0] * m[3] - m[1] * m[2] < 0;
    const g = make("g", { class: `fig ${back ? "fig--back" : "fig--front"} ${cls}` });
    FACETS.forEach((f, i) => make("polygon", { class: `f${i}`, points: f.map((p) => at(m, p).map((x) => x.toFixed(1)).join()).join(" ") }, g));
    if (letters)
      for (const [n, p] of Object.entries(CORNERS)) {
        const c = at(m, D), q = at(m, p), l = dist(c, q);
        const t = make("text", { x: q[0] + ((q[0] - c[0]) / l) * 17, y: q[1] + ((q[1] - c[1]) / l) * 17 + 6, class: "corner" }, g);
        t.textContent = n + letters.trim();
      }
    return g;
  };
  const line = (l, cls, name = "", side = 1, far = 250) => {
    const c = Math.cos(l.t), s = Math.sin(l.t);
    make("line", { x1: l.x - 3000 * c, y1: l.y - 3000 * s, x2: l.x + 3000 * c, y2: l.y + 3000 * s, class: `crease ${cls}` });
    if (name) {
      const t = make("text", { x: l.x + side * far * c - 14 * s, y: l.y + side * far * s + 14 * c + 5, class: "crease__name" });
      t.textContent = name;
    }
  };
  const drag = (node, move, end = () => {}) => {
    node.addEventListener("pointerdown", (e) => {
      e.preventDefault();
      const on = (f) => {
        if (f.pointerId === e.pointerId) move(where(f), f);
      };
      const up = (f) => {
        if (f.pointerId !== e.pointerId) return;
        removeEventListener("pointermove", on);
        removeEventListener("pointerup", up);
        removeEventListener("pointercancel", up);
        end(where(f));
      };
      addEventListener("pointermove", on);
      addEventListener("pointerup", up);
      addEventListener("pointercancel", up);
      move(where(e), e, true);
    });
  };
  const words = (...parts) => step.replaceChildren(...parts.flatMap((p) => (typeof p === "string" ? [...el(`<div>${md(p)}</div>`).childNodes] : [p])));
  const buttons = (...list) => {
    const b = el('<p class="buttons"></p>');
    for (const [name, f, on] of list) {
      const x = el(`<button type="button"${on === undefined ? "" : ` aria-pressed="${on}"`}>${inline(name)}</button>`);
      x.addEventListener("click", f);
      b.append(x);
    }
    return b;
  };

  /* 1. Lay it on. */
  const lay = { round: 0, done: [], lines: [], cur: null, goal: null, busy: false, pull: null };
  const KINDS = ["glide", "turn", "mirror", "shift", "glide", "turn"];
  const rnd = (a, b) => a + Math.random() * (b - a);
  function pair() {
    const kind = KINDS[lay.round % KINDS.length], s = innerWidth < 900 ? 0.62 : 1;
    const from = after(shift(-215 * s, rnd(-60, 90) * s), turn(rnd(-40, 40) * R));
    let goal;
    if (lay.round === 0) goal = after(shift(215 * s, -40 * s), after(turn(38 * R), flip({ x: 0, y: 0, t: 0 })));
    else if (kind === "glide") goal = after(shift(rnd(170, 230) * s, rnd(-90, 60) * s), after(turn(rnd(100, 200) * R), flip({ x: 0, y: 0, t: 0 })));
    else if (kind === "turn") goal = after(shift(rnd(180, 230) * s, rnd(-90, 90) * s), turn(rnd(80, 200) * R));
    else if (kind === "mirror") goal = after(flip({ x: 0, y: 0, t: rnd(75, 105) * R }), from);
    else goal = after(shift(rnd(330, 420) * s, rnd(-80, 60) * s), from);
    Object.assign(lay, { cur: from, from, goal, lines: [], pull: null, over: false });
  }
  const placed = () => Object.values(CORNERS).filter((p) => dist(at(lay.cur, p), at(lay.goal, p)) < 0.6).length;
  async function fold(l) {
    lay.busy = true;
    lay.pull = null;
    const m = lay.cur;
    lay.lines.push(l);
    await glide(620, (u) => {
      lay.cur = after(flip(l, u), m);
      drawLay();
    });
    lay.cur = after(flip(l), m);
    lay.busy = false;
    if (placed() === 3) {
      lay.over = true;
      lay.done.push([lay.goal[0] * lay.goal[3] - lay.goal[1] * lay.goal[2] < 0, lay.lines.length]);
      found.find("three");
    }
    drawLay();
    sayLay();
  }
  function drawLay() {
    svg.replaceChildren();
    figure(lay.goal, "fig--goal", "′");
    lay.lines.forEach((l, i) => line(l, `c${i % 3}`));
    if (lay.pull) line(lay.pull.l, "crease--new");
    if (lay.lines.length)
      for (const p of Object.values(CORNERS)) if (dist(at(lay.cur, p), at(lay.goal, p)) < 0.6) make("circle", { cx: at(lay.goal, p)[0], cy: at(lay.goal, p)[1], r: 12, class: "pinned" });
    figure(lay.cur, "", lay.over || lay.busy ? "" : " ");
    if (lay.busy || lay.over) return;
    if (lay.pull) {
      make("line", { x1: lay.pull.from[0], y1: lay.pull.from[1], x2: lay.pull.to[0], y2: lay.pull.to[1], class: "pull" });
      make("circle", { cx: lay.pull.to[0], cy: lay.pull.to[1], r: 9, class: "grip" });
    }
    for (const p of Object.values(CORNERS)) {
      const q = at(lay.cur, p);
      if (dist(q, at(lay.goal, p)) < 0.6) continue;
      make("circle", { cx: q[0], cy: q[1], r: 7, class: "grip" });
      const h = make("circle", { cx: q[0], cy: q[1], r: 30, class: "hit" });
      drag(
        h,
        (to) => {
          const g = at(lay.goal, p);
          if (dist(to, g) < 30) to = g;
          lay.pull = dist(to, q) < 6 ? null : { from: q, to, l: between(q, to) };
          // The handle must live through its own drag, so only the crease is drawn anew.
          svg.querySelectorAll(".crease--new, .pull, .grip--moving").forEach((n) => n.remove());
          if (lay.pull) {
            line(lay.pull.l, "crease--new");
            make("line", { x1: q[0], y1: q[1], x2: to[0], y2: to[1], class: "pull" });
            make("circle", { cx: to[0], cy: to[1], r: 9, class: "grip grip--moving" });
          }
        },
        () => (lay.pull && dist(lay.pull.to, q) > 14 ? fold(lay.pull.l) : ((lay.pull = null), drawLay())),
      );
    }
  }
  const tally = () => {
    const row = (b) => lay.done.filter((d) => d[0] === b).map((d) => d[1]).join(", ") || "none yet";
    return el(`<table class="tally"><caption>Mirrors you needed</caption><tr><th>same side up</th><td>${row(false)}</td></tr><tr><th>other side up</th><td>${row(true)}</td></tr></table>`);
  };
  const tools = () =>
    buttons(
      ["One fold back", () => { if (lay.busy || !lay.lines.length) return; lay.cur = after(flip(lay.lines.pop()), lay.cur); if (lay.over) { lay.done.pop(); lay.over = false; } drawLay(); sayLay(); }],
      ["Another pair", () => { if (lay.busy) return; lay.round++; pair(); drawLay(); sayLay(); }],
    );
  function sayLay() {
    const n = lay.lines.length, p = placed();
    if (lay.over) {
      const more = lay.done.length >= 3 ? [md("Look at the two rows. Which numbers occur in each?")] : [];
      words(
        `It lies on its goal after **${n === 1 ? "one mirror" : `${n} mirrors`}**. Try ${lay.done.length > 1 ? "some more" : "a few other"} pairs.`,
        tally(),
        ...more.map((h) => el(`<div>${h}</div>`)),
        tools(),
        say(
          "protect",
          "You put one corner after another in its place. Why did a later mirror never move a corner that was already there?",
          "Let $A$ lie on $A'$ already, and let $B$ go to $B'$ next. The mirror between $B$ and $B'$ holds all points that are as far from $B$ as from $B'$. Is $A'$ one of them? $|A'B| = |AB|$, because $A$ lies there, and $|AB| = |A'B'|$, because the shapes are equal. So $A'$ is on the mirror and stays. For the third corner the mirror goes through $A'$ and $B'$ for the same reason.\n\nSo each corner costs at most one mirror, and *three are always enough*.",
        ),
        lay.done.length >= 3 ? buttons(["On to front and back", () => go(1)]) : el("<span></span>"),
      );
      return;
    }
    words(
      n === 0
        ? "Two equal shapes lie on a sheet. Pull a corner of the red one to the corner with the same letter. **The sheet folds, and everything on it goes to the other side of the crease.** Lay the shape on its goal in this way."
        : p === 0
          ? "You may fold anywhere. But so far no corner lies where it should. Pull one of them right onto its goal."
          : p === 1
            ? "One corner is in place. Pull the next one, and watch *where the crease runs* before you let go."
            : "Two corners are in place. One is left.",
      n ? tools() : "How many folds will it take? Guess before you begin.",
    );
  }

  /* 2. Front and back. */
  function sides() {
    svg.replaceChildren();
    const l = { x: 0, y: 0, t: 80 * R }, s = view.narrow ? 0.7 : 1, m = after(shift(-170 * s, 0), turn(-12 * R));
    line(l, "c0");
    figure(m, "", " ");
    figure(after(flip(l), m), "", " ");
    words(
      "A fold shows the other side of the paper. Red becomes white, and white becomes red. Read round the corners $A, B, C$: on one side they go clockwise, on the other against the clock.",
      say(
        "parity",
        "You found at most three. When is it an even number? Can a shape that shows the same side as its goal need three mirrors?",
        "After an even number of mirrors one sees the same side as at the beginning, after an odd number the other one. So if both shapes show the same side, the number is even. It is at most three, so it is $0$ or $2$. If they show different sides, it is $1$ or $3$.\n\nWith two corners in place and the right side up, the third corner is in place without any work.",
        { label: "Compare" },
      ),
      buttons(["Now look at two mirrors", () => go(2)]),
    );
  }

  /* 3. Two mirrors. */
  const two = { P: [10, 30], a: -62 * R, b: -24 * R, far: false, d: [-70, 40], guess: null, pin: null, moved: 0 };
  const start2 = () => after(shift(view.narrow ? -190 : -250, view.narrow ? 60 : 110), after(turn(20 * R), [0.8, 0, 0, 0.8, 0, 0]));
  const lines2 = () => {
    if (!two.far) return [{ x: two.P[0], y: two.P[1], t: two.a }, { x: two.P[0], y: two.P[1], t: two.b }];
    const t = 78 * R;
    return two.d.map((d) => ({ x: d, y: 0, t }));
  };
  const ring = (P, r, t, name) => {
    make("circle", { cx: P[0], cy: P[1], r, class: "ring" });
    const q = [P[0] + r * Math.cos(t), P[1] + r * Math.sin(t)];
    make("circle", { cx: q[0], cy: q[1], r: 13, class: "grip grip--ring" });
    return make("circle", { cx: q[0], cy: q[1], r: 34, class: "hit", "aria-label": name });
  };
  const knob = (q) => {
    make("circle", { cx: q[0], cy: q[1], r: 8, class: "grip" });
    return make("circle", { cx: q[0], cy: q[1], r: 28, class: "hit" });
  };
  /** Redraws while a handle is held: the picture is new, the drag listens to the window. */
  const angle = (p, c) => Math.atan2(p[1] - c[1], p[0] - c[0]);
  function draw2() {
    svg.replaceChildren();
    const [l, m] = lines2(), F = start2(), F1 = after(flip(l), F), F2 = after(flip(m), F1);
    line(l, "c0", "first", 1, view.narrow ? 250 : 300);
    line(m, "c1", "second", 1, view.narrow ? 250 : 300);
    if (two.pin) figure(two.pin, "fig--pin");
    figure(F1, "fig--ghost");
    figure(F);
    figure(F2);
    if (two.far) {
      const n = [-Math.sin(l.t), Math.cos(l.t)], d = off([m.x, m.y], l), c = at(F, D);
      make("line", { x1: c[0], y1: c[1], x2: c[0] + 2 * d * n[0], y2: c[1] + 2 * d * n[1], class: "arrow" });
      const y = view.narrow ? 170 : 215;
      [0, 1].forEach((i) => drag(knob([two.d[i] + y / Math.tan(78 * R) * -1, -y]), (p) => { two.d[i] = p[0] + y / Math.tan(78 * R); two.pin = null; draw2(); }));
      const mid = (two.d[0] + two.d[1]) / 2;
      make("rect", { x: mid - 24, y: -11, width: 48, height: 22, rx: 11, class: "grip grip--ring" });
      const h = make("circle", { cx: mid, cy: 0, r: 34, class: "hit" });
      let g0, d0;
      drag(h, (p, _, first) => {
        if (first) { g0 = p[0]; d0 = [...two.d]; two.pin = F2; return; }
        two.d = d0.map((x) => x + p[0] - g0);
        two.moved += 1;
        draw2();
      }, tell2);
      read(`distance ${Math.round(Math.abs(d))}, shift ${Math.round(2 * Math.abs(d))}`);
      return;
    }
    const c = two.P, r = view.narrow ? 120 : 150, q = at(F, D), q2 = at(F2, D), rr = dist(q, c), dt = 2 * (two.b - two.a);
    make("path", { d: `M${q} A${rr} ${rr} 0 ${Math.abs(dt) % (2 * Math.PI) > Math.PI ? 1 : 0} ${dt > 0 ? 1 : 0} ${q2}`, class: "arrow" });
    const e = r + (view.narrow ? 90 : 100);
    drag(knob([c[0] + e * Math.cos(two.a), c[1] + e * Math.sin(two.a)]), (p) => { two.a = angle(p, c); two.pin = null; draw2(); });
    drag(knob([c[0] + e * Math.cos(two.b), c[1] + e * Math.sin(two.b)]), (p) => { two.b = angle(p, c); two.pin = null; draw2(); });
    let g0, s0;
    drag(ring(c, r, (two.a + two.b) / 2, "Turn both mirrors"), (p, _, first) => {
      if (first) { g0 = angle(p, c); s0 = [two.a, two.b]; two.pin = F2; return; }
      two.a = s0[0] + angle(p, c) - g0;
      two.b = s0[1] + angle(p, c) - g0;
      two.moved += 1;
      draw2();
    }, tell2);
    let deg = (((two.b - two.a) / R) % 180 + 180) % 180;
    if (deg > 90) deg = 180 - deg;
    read(`mirrors ${Math.round(deg)}° apart, turn ${Math.round(2 * deg)}°`);
  }
  const read = (t) => {
    const o = step.querySelector(".read");
    if (o) o.textContent = t;
  };
  function tell2() {
    if (two.moved > 4 && !two.told) {
      two.told = true;
      found.find("two");
      say2();
    }
  }
  function say2() {
    const g = (k) => () => { two.guess = k; say2(); };
    words(
      "First one mirror, then the other. Between them, pale, is where the shape is after the first. The arrow shows what both do together. Move either mirror by its end.",
      el('<p class="read"></p>'),
      two.far ? "The mirrors are parallel. Slide *both together* by the bar in the middle." : "Now turn *both mirrors together*, by the ring. What will the last shape do?",
      ...(two.far ? [] : [buttons(["turn with them", g(0), two.guess === 0], ["turn twice as far", g(1), two.guess === 1], ["stay where it is", g(2), two.guess === 2])]),
      ...(two.told
        ? [
            `The last shape **does not move**${two.guess === null || two.far ? "" : two.guess === 2 ? ", as you said" : ", against what you said"}. Only the one in between does.`,
            say(
              "two",
              "Why does only the angle between the mirrors count, and not where they stand?",
              "Look from the crossing, and let a point stand at the angle $\\varphi$. A mirror at the angle $\\alpha$ sends it to $2\\alpha - \\varphi$, at the same distance. The second mirror, at $\\beta$, sends that to\n\n$$2\\beta - (2\\alpha - \\varphi) = \\varphi + 2(\\beta - \\alpha) .$$\n\nSo the two make a turn by twice the angle from the first to the second, and $\\alpha$ and $\\beta$ occur only in $\\beta - \\alpha$. For parallel mirrors put places on a line across them in the place of angles. The same line of calculation gives a shift by twice the distance.",
            ),
          ]
        : []),
      buttons([two.far ? "Let them cross" : "Make them parallel", () => { two.far = !two.far; two.pin = null; say2(); draw2(); }], ...(two.told ? [["Use this on three mirrors", () => go(3)]] : [])),
    );
  }

  /* 4. Three mirrors. */
  const three = {};
  function set3() {
    const s = view.narrow ? 0.66 : 1;
    Object.assign(three, { a: { x: -150 * s, y: 0, t: 62 * R }, b: { x: -30 * s, y: 20 * s, t: 100 * R }, c: { x: 120 * s, y: 60 * s, t: -28 * R }, phase: 0 });
    three.F = after(shift(-255 * s, (view.narrow ? 70 : 60)), after(turn(-15 * R), [0.62, 0, 0, 0.62, 0, 0]));
    three.end = after(flip(three.c), after(flip(three.b), after(flip(three.a), three.F)));
  }
  /** The smallest angle by which `l` must turn to stand at `want`, modulo half a turn. */
  const rest = (l, want) => {
    const d = (want - l) % Math.PI;
    return d > Math.PI / 2 ? d - Math.PI : d < -Math.PI / 2 ? d + Math.PI : d;
  };
  function draw3() {
    svg.replaceChildren();
    const { a, b, c, F } = three, F1 = after(flip(a), F), F2 = after(flip(b), F1), F3 = after(flip(c), F2);
    line(a, "c0", "1", -1);
    line(b, "c1", "2", -1);
    line(c, "c2", "3");
    figure(F1, "fig--ghost");
    figure(F2, "fig--ghost");
    figure(F);
    figure(F3);
    if (three.phase < 2) {
      const [l, m, want] = three.phase === 0 ? [a, b, c.t + Math.PI / 2] : [b, c, a.t], P = cross(l, m);
      let g0, s0;
      drag(ring(P, view.narrow ? 80 : 95, (l.t + m.t) / 2, "Turn the pair"), (p, _, first) => {
        if (first) { g0 = angle(p, P); s0 = [l, m]; return; }
        let t = angle(p, P) - g0;
        // In the first part mirror 2 must come to stand across mirror 3, in the second beside mirror 1.
        const lead = three.phase === 0 ? s0[1] : s0[0], r = rest(lead.t + t, want);
        const near = Math.abs(r) < 3.5 * R;
        if (near) t += r;
        const [l2, m2] = s0.map((x) => swing(x, t, P));
        if (three.phase === 0) Object.assign(three, { a: l2, b: m2 });
        else Object.assign(three, { b: l2, c: m2 });
        three.near = near;
        draw3();
      }, () => {
        if (!three.near) return;
        three.near = false;
        three.phase++;
        if (three.phase === 2) found.find("glide");
        draw3();
        say3();
      });
    } else {
      const n = [-Math.sin(a.t), Math.cos(a.t)], d = 2 * off([b.x, b.y], a), q = at(F, D);
      make("line", { x1: q[0], y1: q[1], x2: q[0] + d * n[0], y2: q[1] + d * n[1], class: "arrow" });
    }
  }
  async function play3() {
    if (three.busy) return;
    three.busy = true;
    const { a, b, c, F } = three, n = [-Math.sin(a.t), Math.cos(a.t)], d = 2 * off([b.x, b.y], a), put = (m) => { svg.replaceChildren(); line(c, "c2", "3"); figure(three.end, "fig--goal"); figure(m); };
    await glide(900, (u) => put(after(shift(u * d * n[0], u * d * n[1]), F)));
    const G = after(shift(d * n[0], d * n[1]), F);
    await glide(800, (u) => put(after(flip(c, u), G)));
    three.busy = false;
  }
  function say3() {
    if (three.phase === 0) return words("Three mirrors, one after the other. It looks like a tangle. But you know that a crossing pair *may be turned about its crossing*, and nothing changes in the end.\n\n**Turn mirrors 1 and 2 by the ring, until mirror 2 stands at a right angle to mirror 3.**");
    if (three.phase === 1) return words("The last shape has not moved. Now 2 and 3 are a pair at a right angle.\n\n**Turn this pair, until mirror 2 runs beside mirror 1.** Mirror 3 goes with it.");
    words(
      "Look at what is left. Mirrors 1 and 2 are parallel, so together they are a shift. Mirror 3 stands across both, so the shift runs *along* mirror 3. **A shift along a line, and a mirror in this line: a glide.** You leave one with every pair of footprints.",
      buttons(["See it move", play3], ["Begin again", () => { set3(); draw3(); say3(); }], ["Use two mirrors for ever", () => go(4)]),
      say(
        "special",
        "You had three mirrors of which 1 and 2 cross. What if they do not, or if all three go through one point?",
        "If 1 and 2 are parallel and 3 crosses them, begin with the pair 2 and 3, and turn it a little. Then 1 and 2 cross. If all three are parallel, slide the pair 1 and 2 until 2 lies on 3. The two cancel, and one mirror is left. The same happens if all three go through one point: turn the first pair until 2 lies on 3.\n\nSo three mirrors are one mirror or a glide.",
      ),
    );
  }

  /* 5. Again and again. */
  const many = { deg: 36, odd: false };
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  function draw5() {
    svg.replaceChildren();
    const s = view.narrow ? 0.8 : 1, base = -90 * R, th = many.odd ? ((Math.sqrt(5) - 1) / 2) * Math.PI : many.deg * R, q = many.odd ? 75 : 180 / gcd(many.deg, 180);
    const l = { x: 0, y: 0, t: base }, m = { x: 0, y: 0, t: base + th }, k = 0.62 * s;
    const F = after(turn(base + Math.min(th, 40 * R) / 2 + 90 * R), after(shift(0, -190 * s), [k, 0, 0, k, 0, 0]));
    const G = after(flip(l), F);
    for (let i = q - 1; i > 0; i--) {
      const t = turn(2 * th * i);
      figure(after(t, G), q > 20 ? "fig--many" : "");
      figure(after(t, F), q > 20 ? "fig--many" : "");
    }
    figure(G);
    line(l, "c0");
    line(m, "c1");
    figure(F, "fig--first");
    const e = view.narrow ? 262 : 290;
    drag(knob([e * Math.cos(m.t), e * Math.sin(m.t)]), (p) => {
      let d = Math.round((angle(p, [0, 0]) - base) / R);
      d = ((d % 180) + 180) % 180;
      many.deg = Math.min(179, Math.max(1, d));
      many.odd = false;
      draw5();
    });
    read(many.odd ? `${((th / R) % 180).toFixed(3)}…°: the first ${2 * q} pictures, and there is no end` : `${many.deg}°: ${2 * q} pictures`);
  }
  function say5() {
    words(
      "Two mirrors that cross. This time you may use both *as often as you like*. All the pictures of the shape are drawn. Move the second mirror by its end.",
      el('<p class="read"></p>'),
      buttons(...[36, 45, 72, 37].map((d) => [`${d}°`, () => { Object.assign(many, { deg: d, odd: false }); draw5(); }]), ["An angle that is no fraction", () => { many.odd = true; draw5(); }]),
      say(
        "again",
        "At 36° and at 72° there are ten pictures, at 45° eight, at 37° there are 360. When does it end, and with how many?",
        "Both mirrors together are a turn by $2\\theta$. After $k$ rounds the shape has turned by $2k\\theta$. It is back at its place if $2k\\theta$ is a multiple of $360°$. So it ends exactly if $\\theta = \\frac pq \\cdot 180°$ with whole numbers $p$ and $q$. In lowest terms there are $q$ turns, and $q$ more pictures with the other side up. Here $36 = \\frac15 \\cdot 180$ and $72 = \\frac25 \\cdot 180$, while $37 = \\frac{37}{180} \\cdot 180$.",
        { label: "Compare" },
      ),
      say(
        "centre",
        "Now suppose that somebody shows you finitely many motions, closed under doing one after another. Why must they all leave one point alone?",
        "Take any point, and all its pictures under the motions. There are finitely many. Let $M$ be their average. One more motion only exchanges the pictures among themselves, and a motion takes averages to averages. So it leaves $M$ alone.\n\nA shift or a glide leaves no point alone. So only turns about $M$ and mirrors through $M$ are left. Take the smallest turn, by $\\varphi > 0$. Every other one is a multiple of it, for otherwise what remains would be a smaller one. So the turns are the parts of a full turn. (If there is none but the turn by $0$, nothing is to be shown.) If there is a mirror $s$, then for every other mirror $s'$ the pair $s's$ is one of these turns, and so there are as many mirrors as turns.",
      ),
    );
  }

  root.addEventListener("told", (e) => {
    const id = e.target.querySelector("textarea").id;
    if (id === "say-parity") found.find("parity");
    if (id === "say-centre") found.find("again");
  });
  const STEPS = [
    ["Lay it on", () => { if (!lay.cur) pair(); drawLay(); sayLay(); }],
    ["Front and back", sides],
    ["Two mirrors", () => { say2(); draw2(); }],
    ["Three", () => { set3(); draw3(); say3(); }],
    ["Again and again", () => { say5(); draw5(); }],
  ];
  let now = 0;
  function go(i) {
    now = i;
    nav.innerHTML = STEPS.map(([n], k) => `<button type="button"${k === i ? ' aria-current="step"' : ""}>${n}</button>`).join("");
    nav.querySelectorAll("button").forEach((b, k) => b.addEventListener("click", () => go(k)));
    fit();
    STEPS[i][1]();
    if (view.narrow && paper.getBoundingClientRect().top < 0) paper.scrollIntoView({ block: "start" });
  }
  const size = new ResizeObserver(() => {
    fit();
    if (now === 1) sides();
  });
  go(0);
  size.observe(paper);
  return () => size.disconnect();
}
