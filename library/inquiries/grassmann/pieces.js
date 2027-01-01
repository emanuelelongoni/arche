// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
const any = (n) => Math.floor(Math.random() * n);
let serial = 0;
/** A window of the picture through which something without an end is seen. */
const pane = (svg, x, y, w, h) => {
  const id = `hold-${++serial}`;
  S("rect", { x, y, width: w, height: h }, S("clipPath", { id }, svg));
  return group(svg, { "clip-path": `url(#${id})` });
};
const bar = (g, p, q, cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, g);
const dot = (g, p, r, cls) => S("circle", { cx: p[0], cy: p[1], r, class: cls }, g);
const shape = (g, l, cls) => S("polygon", { points: l.map((p) => p.map((x) => x.toFixed(1)).join()).join(" "), class: cls }, g);
const name = (g, p, text, cls = "name") => (S("text", { x: p[0], y: p[1], class: cls }, g).textContent = text);
/** An arrow on the screen; very short ones are left out. */
const arrow = (g, p, v, cls = "arrow") => {
  const l = Math.hypot(...v);
  if (l < 2) return;
  const u = v.map((x) => x / l), q = X.add(p, v), k = Math.min(11, l * 0.6), b = X.add(q, u, -k), n = [-u[1] * k * 0.5, u[0] * k * 0.5];
  bar(g, p, b, cls);
  shape(g, [q, X.add(b, n), X.add(b, n, -1)], `${cls} head`);
};
/** How space is drawn: turned by `turn` about the upright axis, seen from `up` above the horizon, both in degrees. */
const eye = (turn, up, scale, [ox, oy], tall = 1) => {
  const [c, s, k, l] = [Math.cos((turn * Math.PI) / 180), Math.sin((turn * Math.PI) / 180), Math.sin((up * Math.PI) / 180), Math.cos((up * Math.PI) / 180)];
  return ([x, y, z]) => [ox + scale * (c * x - s * y), oy - scale * (k * (s * x + c * y) + l * tall * z)];
};
const round = (deg, r, [x, y]) => [x + r * Math.cos((deg * Math.PI) / 180), y - r * Math.sin((deg * Math.PI) / 180)];
const PINS = [90, 210, 330];

/** The name of an edge: its direction and its two other coordinates. */
const code = (e) => "xyz"[e.k] + e.a.filter((_, i) => i !== e.k).join("");
const HIDDEN = ["x00", "x01", "y00", "y11", "z01", "z11"];

/** A cube whose edges can carry rods, with some rods at the beginning. */
function cube(box, start) {
  const W = 480, H = 430, see = eye(38, 24, 168, [218, 372]), first = X.edges.map((e) => start.includes(code(e)));
  let on = [...first];
  const svg = picture(box, `0 0 ${W} ${H}`, "A cube. Each of its twelve edges can carry a rod"), says = line(), back = group(svg), g = group(svg), top = group(svg, { class: "still" });
  svg.setAttribute("role", "group");
  shape(back, [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]].map(see), "floor");
  const names = ["x", "y", "z"], rods = X.edges.map((e, i) => {
    const r = group(g, { class: "edge" }), p = see(e.a), q = see(X.add(e.a, e.d)), long = [see(X.add(e.a, e.d, -0.42)), see(X.add(e.a, e.d, 1.42))];
    const u = X.add(q, p, -1), l = Math.hypot(...u) / 15, w = [-u[1] / l, u[0] / l];
    shape(r, [X.add(p, w), X.add(q, w), X.add(q, w, -1), X.add(p, w, -1)], "strip");
    bar(r, ...long, "long");
    bar(r, p, q, "side");
    const at = names.filter((_, k) => k !== e.k).map((n) => `${n} = ${e.a[names.indexOf(n)]}`).join(", ");
    press(r, `Edge in the direction ${names[e.k]}, ${at}`, () => {
      on[i] = !on[i];
      draw();
    });
    return r;
  });
  const draw = () => {
    rods.forEach((r, i) => {
      r.classList.toggle("on", on[i]);
      r.setAttribute("aria-pressed", on[i]);
    });
    const b = X.block(on);
    top.replaceChildren();
    for (const c of X.corners) {
      const p = see(c);
      if (b.motion) arrow(top, p, X.add(see(X.add(c, X.velocity(b.motion, c), 0.36)), p, -1), "arrow");
      dot(top, p, 4, "pin");
    }
    [[[1.6, 0, 0], "x"], [[0, 1.6, 0], "y"], [[0, 0, 1.9], "z"]].forEach(([p, t]) => name(top, see(p), t));
    name(top, X.add(see([0, 0, 0]), [-27, 7]), "0");
    say(says, X.blockWords(b));
  };
  box.append(says, buttons([["Take all rods away", () => {
    on = on.map(() => false);
    draw();
  }], ...(start.length ? [["The six rods from the beginning", () => {
    on = [...first];
    draw();
  }]] : [])]));
  draw();
}

export const pieces = {
  plate(box) {
    const W = 480, H = 440, mid = [240, 232], pins = PINS.map((d) => round(d, 58, mid)), start = PINS.map((d, i) => X.add(pins[i], round(d - 62, 88, [0, 0])));
    let ends = start.map((p) => [...p]);
    const svg = picture(box, `0 0 ${W} ${H}`, "A round plate, held by three rods"), says = line();
    svg.setAttribute("role", "group");
    const under = pane(svg, 0, 0, W, H), over = group(svg), lines = () => pins.map((p, i) => X.lineOf(p, ends[i]));
    /** An end stays in the picture and outside the plate. At the exact middle no direction is given, and there is no answer. */
    const allowed = (p) => {
      const q = [Math.min(W - 18, Math.max(18, p[0])), Math.min(H - 18, Math.max(18, p[1]))], v = X.add(q, mid, -1), l = Math.hypot(...v);
      if (l < 1e-6) return null;
      return l < 98 ? X.add(mid, X.times(98 / l, v)) : q;
    };
    const draw = () => {
      under.replaceChildren();
      over.replaceChildren();
      const l = lines(), s = X.plate(l), loose = s.centre || s.shift;
      l.forEach((m, i) => {
        const u = X.times(900, [-m[1], m[0]]);
        bar(under, X.add(pins[i], u), X.add(pins[i], u, -1), "far");
      });
      dot(under, mid, 74, "disc");
      pins.forEach((p, i) => bar(under, p, ends[i], "rod"));
      if (loose) {
        const v = s.centre ? pins.concat([mid]).map((p) => X.about(s.centre, p)) : pins.concat([mid]).map(() => s.shift), most = Math.max(...v.map((x) => Math.hypot(...x)));
        pins.concat([mid]).forEach((p, i) => arrow(over, p, X.times(46 / most, v[i]), "arrow"));
        if (s.centre) dot(under, s.centre, 8, "gold");
      }
      pins.forEach((p) => dot(over, p, 5, "pin"));
      grips.forEach((g) => g.draw());
      say(says, X.plateWords(s, s.centre && (s.centre[0] < 0 || s.centre[0] > W || s.centre[1] < 0 || s.centre[1] > H)));
    };
    const grips = ends.map((_, i) => grip(svg, {
      label: () => `The outer end of rod ${i + 1}`,
      cls: "",
      step: 10,
      at: () => ends[i],
      to: (p) => {
        const q = allowed(p);
        if (!q) return; // the end stays where it was, without snapping
        ends[i] = allowed(X.snap(pins[i], q, lines().filter((_, j) => j !== i))) ?? q;
        draw();
      },
    }));
    box.append(says, buttons([["From the beginning", () => {
      ends = start.map((p) => [...p]);
      draw();
    }]]));
    draw();
  },

  rods(box) {
    cube(box, []);
  },

  door(box) {
    cube(box, ["x00", "x01", "x10", "y00", "y10", "z00"]);
  },

  hidden(box) {
    cube(box, HIDDEN);
  },

  screw(box) {
    let deg = 0;
    const svg = picture(box, "0 0 480 470", "A cube that turns about a slanted line and slides along it"), g = group(svg), says = line(), see = eye(38, 24, 130, [218, 330]);
    const rods = X.edges.filter((e) => HIDDEN.includes(code(e))), at = (c, d) => see(X.along(c, d));
    const draw = () => {
      g.replaceChildren();
      bar(g, see([-0.75, 0.5, -0.75]), see([1.75, 0.5, 1.75]), "golden");
      for (const e of rods) bar(g, see(X.add(e.a, e.d, -0.42)), see(X.add(e.a, e.d, 1.42)), "ghost");
      for (const c of X.corners) S("polyline", { points: X.range(Math.abs(deg) / 5 + 1).map((k) => at(c, Math.sign(deg) * 5 * k).map((x) => x.toFixed(1)).join()).join(" "), class: "way" }, g);
      for (const e of X.edges) bar(g, at(e.a, deg), at(X.add(e.a, e.d), deg), "edgeline");
      for (const c of X.corners) dot(g, at(c, deg), 4, "pin");
      say(says, X.screwWords(deg));
    };
    box.append(says, slider("Turn", -120, 120, 5, deg, (v) => {
      deg = +v;
      draw();
    }));
    draw();
  },

  still(box) {
    const W = 480, H = 480, at = ([x, y]) => [240 + 52 * x, 240 - 52 * y];
    let c = X.still(any), l = [], last = null, presses = 0;
    const svg = picture(box, `0 0 ${W} ${H}`, "Seven times seven points of a block, seen from above"), says = line(), arrows = group(svg, { class: "still" });
    svg.setAttribute("role", "group");
    const spots = X.range(49).map((i) => {
      const x = [(i % 7) - 3, 3 - Math.floor(i / 7)], p = at(x), g = group(svg, { class: "spot" });
      S("rect", { x: p[0] - 26, y: p[1] - 26, width: 52, height: 52, fill: "transparent" }, g);
      dot(g, p, 6);
      press(g, `The point ${x.join(", ")}`, () => {
        if (!l.some((y) => y.join() === x.join())) l.push(x);
        last = x;
        presses++;
        draw();
      });
      return [x, g];
    });
    const draw = () => {
      arrows.replaceChildren();
      for (const x of l) arrow(arrows, at(x), X.times(12, X.about(c, x)).map((v, i) => (i ? -v : v)), "arrow");
      spots.forEach(([x, g]) => {
        const seen = l.some((y) => y.join() === x.join());
        g.classList.toggle("seen", seen);
        g.classList.toggle("found", seen && x.join() === c.join());
      });
      say(says, X.stillWords(c, last, presses));
    };
    box.append(says, buttons([["Another motion", () => {
      const old = c.join();
      while (c.join() === old) c = X.still(any);
      l = [];
      presses = 0;
      draw();
    }]]));
    draw();
  },

  four(box) {
    const W = 640, H = 430;
    let c = 1, turn = 24;
    const svg = picture(box, `0 0 ${W} ${H}`, "Four rods in space, and the lines that meet or are parallel to each of them"), g = pane(svg, 0, 0, W, H), says = line();
    const draw = () => {
      g.replaceChildren();
      const see = eye(turn, 22, 42, [235, 285], 2.6), rod = (a, d, s, t, cls, n) => {
        bar(g, see(X.add(a, d, s)), see(X.add(a, d, t)), cls);
        if (n) name(g, X.add(see(X.add(a, d, t)), [0, -9]), n);
      };
      const [r1, r2, r3, r4] = X.fourRods(c);
      for (const [d, t] of [[[1, 0, 0], "x"], [[0, 1, 0], "y"]]) {
        bar(g, see(X.times(-3.5, d)), see(X.times(8, d)), "far");
        name(g, X.add(see(X.times(8.2, d)), [0, 5]), t);
      }
      rod(...r1, -3, 7.2, "rod", "1");
      rod(...r2, -3, 7.2, "rod", "2");
      rod(...r3, -1.2, 2.2, "rod", "3");
      rod(...r4, 3.4, -3.4, "rod mine", "4");
      dot(g, see([0, 0, 0]), 4, "pin");
      name(g, X.add(see([0, 0, 0]), [-4, 24]), "0");
      for (const [a, b] of X.common(c)) {
        const p = [a, 0, 0], d = [-a, b, 1];
        bar(g, see(X.add(p, d, -4)), see(X.add(p, d, 5)), "golden");
        [0, 1, 0.5].concat(Math.abs(a) > 1e-9 ? [1 - 1 / a] : []).forEach((s) => dot(g, see(X.add(p, d, s)), 6, "gold"));
      }
      say(says, X.fourWords(c));
    };
    box.append(says, slider("The fourth rod, $c$", -1, 4, 0.25, c, (v) => {
      c = +v;
      draw();
    }), slider("Walk around", -80, 60, 2, turn, (v) => {
      turn = +v;
      draw();
    }));
    draw();
  },

  useless(box) {
    let r = 2, m = 1;
    const both = el('<div class="both"></div>'), says = line();
    box.append(both, says);
    const above = picture(both, "0 0 320 320", "Seen from above: the axis, the point, and how it moves sideways"), front = picture(both, "0 0 320 320", "Seen from the front: the velocity of the point, and the rod"), a = group(above), f = pane(front, 0, 0, 320, 320);
    const draw = () => {
      a.replaceChildren();
      f.replaceChildren();
      const o = [120, 100], p = [120, 100 + 40 * r];
      name(a, [160, 310], "from above");
      if (r) dot(a, o, 40 * r, "path");
      bar(a, o, p, "far");
      dot(a, o, 6, "pin");
      name(a, [o[0] + 12, o[1] - 10], "axis", "name left");
      arrow(a, p, [40 * r, 0]);
      dot(a, p, 7, "mine");
      const q = [150, 165], n = Math.hypot(1, m), u = [1 / n, -m / n], waste = r + m === 0;
      name(f, [160, 310], "from the front");
      bar(f, X.add(q, u, 118), X.add(q, u, -118), `rod${waste ? " wasted" : ""}`);
      if (waste) shape(f, [q, X.add(q, u, 16), X.add(X.add(q, u, 16), [-u[1] * -16, u[0] * -16]), X.add(q, [-u[1] * -16, u[0] * -16])], "square");
      arrow(f, q, [40 * r, -40]);
      dot(f, q, 7, "mine");
      say(says, X.uselessWords(r, m));
    };
    box.append(slider("Distance $r$ from the axis", 0, 4, 0.5, r, (v) => {
      r = +v;
      draw();
    }), slider("Slope of the rod", -4, 4, 0.5, m, (v) => {
      m = +v;
      draw();
    }));
    draw();
  },

  platform(box) {
    let deg = 0, seen = 0;
    const both = el('<div class="both"></div>'), says = line();
    box.append(both, says);
    const space = picture(both, "0 0 360 360", "A platform on six rods"), above = picture(both, "0 0 360 360", "The platform seen from above, with three lines"), s = group(space), a = pane(above, 0, 0, 360, 360);
    const see = eye(12, 24, 135, [180, 265], 1.25), top = ([x, y]) => [180 + 135 * x, 195 - 135 * y];
    const draw = () => {
      s.replaceChildren();
      a.replaceChildren();
      const P = X.platform(deg), { A, B } = P;
      shape(s, A.map(see), "floor");
      shape(s, [B[seen], ...A.filter((_, i) => i !== seen)].map(see), "plane");
      X.rodsOf(P).forEach(([p, q]) => bar(s, see(p), see(q), "rod slim"));
      shape(s, B.map(see), "disc thin");
      A.forEach((p, i) => (dot(s, see(p), 5, "pin"), name(s, X.add(see(p), [i === 1 ? -20 : 20, 18]), `A${"₁₂₃"[i]}`)));
      B.forEach((p, i) => (dot(s, see(p), 5, "pin"), name(s, X.add(see(p), [0, -12]), `B${"₁₂₃"[i]}`)));
      shape(a, A.map(top), "floor");
      B.forEach((p, i) => {
        const [j, k] = X.range(3).filter((x) => x !== i), d = X.times(3, X.add(A[k], A[j], -1));
        bar(a, top(X.add(p, d)), top(X.add(p, d, -1)), `golden${i === seen ? "" : " pale"}`);
      });
      shape(a, B.map(top), "disc thin");
      A.forEach((p, i) => name(a, X.add(top(p), [[0, -12], [-14, 20], [14, 20]][i]), `A${"₁₂₃"[i]}`));
      B.forEach((p, i) => {
        dot(a, top(p), 5, "pin");
        name(a, top(X.times(0.62, p)).map((x, n) => x + n * 5), `B${"₁₂₃"[i]}`);
      });
      if (deg === 90) {
        dot(a, top([0, 0]), 8, "gold");
        const m = X.solve(X.rodsOf(P).map(([p, q]) => X.row(q, X.add(p, q, -1)))).left[0], v = B.map((p) => X.velocity(m, p)), k = 0.45 / X.size(v[0]);
        B.forEach((p, i) => (arrow(s, see(p), X.add(see(X.add(p, v[i], k)), see(p), -1)), arrow(a, top(p), X.add(top(X.add(p, v[i], k)), top(p), -1))));
      }
      say(says, X.platformWords(deg));
    };
    box.append(choice(X.range(3).map((i) => [i, `Corner $B_${i + 1}$`]), 0, (i) => {
      seen = i;
      draw();
    }), slider("Turn of the platform", 0, 180, 5, deg, (v) => {
      deg = +v;
      draw();
    }));
    draw();
  },

  play(box) {
    let e = 0;
    const both = el('<div class="both"></div>'), says = line(), k = 7.2, mid = [180, 168];
    box.append(both, says);
    const views = ["Rods that point to the middle", "Rods along the rim"].map((t) => {
      const svg = picture(both, "0 0 360 330", t);
      name(svg, [180, 320], t);
      return group(svg);
    });
    const draw = () => {
      const turn = [X.playMiddle(e / 100), X.playRim(e / 100)].map((x) => (x * 180) / Math.PI);
      views.forEach((g, i) => {
        g.replaceChildren();
        dot(g, mid, 10 * k, "disc");
        for (const s of [-1, 1]) if (e && (!i || s < 0)) for (const d of PINS) {
          const p = round(d + s * turn[i], 10 * k, mid);
          bar(g, mid, p, "reach");
        }
        for (const d of PINS) {
          const p = round(d, 10 * k, mid);
          bar(g, mid, p, "far");
          bar(g, p, i ? X.add(p, round(d + 90, 10 * k, [0, 0])) : round(d, 20 * k, mid), "rod slim");
          dot(g, p, 5, "pin");
          dot(g, i ? X.add(p, round(d + 90, 10 * k, [0, 0])) : round(d, 20 * k, mid), 5, "pin");
        }
      });
      say(says, X.playWords(e));
    };
    box.append(slider("Play of each rod", 0, 5, 0.5, e, (v) => {
      e = +v;
      draw();
    }));
    draw();
  },
};
