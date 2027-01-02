// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const seg = (to, p, q, cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, to);
const dot = (to, [cx, cy], r, cls) => S("circle", { cx, cy, r, class: cls }, to);
const poly = (to, pts, cls) => S("polygon", { points: pts.map((p) => p.join()).join(" "), class: cls }, to);
/** Many dots as one path, so that the copy can be moved as a sheet. */
const ink = (pts, r) => pts.map(([x, y]) => `M${(x - r).toFixed(1)} ${y.toFixed(1)}a${r} ${r} 0 1 0 ${2 * r} 0a${r} ${r} 0 1 0 ${-2 * r} 0`).join("");
const sprinkle = (random, n, [x0, x1], [y0, y1]) => Array.from({ length: n }, () => [x0 + (x1 - x0) * random(), y0 + (y1 - y0) * random()]);
const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;
const inside = ([x, y], w, h, edge = 20) => [Math.min(w - edge, Math.max(edge, x)), Math.min(h - edge, Math.max(edge, y))];

export const pieces = {
  glass(box) {
    const random = X.dice(20261228), svg = used(box, "0 0 640 480", "A sheet of dots and its copy"), says = line();
    let kind = "turn", much = 3, mark = [320, 240], centre, tilt, moved = false;
    const one = S("path", { class: "ink" }, svg), two = S("path", { class: "ink ink--copy" }, svg);
    const pin = grip(svg, { label: () => "Your mark", cls: "mark", step: 8, at: () => mark, to: (p) => ((mark = inside(p, 640, 480)), (moved = true), draw()) });
    const draw = () => {
      const m = kind === "turn" ? X.turn(centre, X.rad(much)) : kind === "slide" ? X.shift(2.4 * much * Math.cos(tilt), 2.4 * much * Math.sin(tilt)) : X.glide(centre, tilt, 4 * much);
      two.setAttribute("transform", `matrix(${m.join(" ")})`);
      pin.draw();
      pin.style.display = kind === "turn" ? "" : "none";
      const off = Math.round(X.dist(mark, centre) / 4);
      say(says, kind === "turn" ? (moved ? `The copy is turned by $${much}^\\circ$. ${off < 4 ? "Your mark is at the place about which it turns." : `On a sheet $16$ cm wide your mark would be $${off}$ mm away from the place about which it turns.`}` : `The copy is turned by $${much}^\\circ$. Pull the mark to the place where you see the middle.`) : kind === "slide" ? "The copy is only shifted. All dots have moved in the same direction." : "The copy lies back to front.");
    };
    const fresh = () => {
      const dots = sprinkle(random, 2100, [-240, 880], [-300, 780]);
      for (const p of [one, two]) p.setAttribute("d", ink(dots, 2.1));
      centre = [150 + 340 * random(), 110 + 260 * random()];
      tilt = 0.3 + 0.9 * random();
      mark = [320, 455];
      moved = false;
      draw();
    };
    box.append(says, choice([["turn", "Turned"], ["slide", "Shifted"], ["over", "Turned over"]], kind, (v) => ((kind = v), draw())), slider("How far", 0, 20, 0.5, much, (v) => ((much = v), draw())), buttons([["Another sheet", fresh]]));
    fresh();
  },

  midline(box) {
    const random = X.dice(77), svg = picture(box, "0 0 640 460", "Dots, their copies, and what lies between"), says = line();
    let kind = "over", shown = 0, dots, m;
    const draw = () => {
      svg.replaceChildren();
      for (const p of dots) {
        const q = X.go(m, p);
        if (shown > 0) seg(svg, p, q, "thread");
      }
      for (const p of dots) dot(svg, p, 4, "ink"), dot(svg, X.go(m, p), 4, "ink ink--copy");
      if (shown > 1) for (const p of dots) dot(svg, X.middle(p, X.go(m, p)), 5, "mid");
      say(says, shown === 0 ? "Black is the sheet, and the other colour is its copy." : shown === 1 ? "Each dot is joined to its own copy." : kind === "over" ? "All the middles lie on one line." : "The middles make the picture of the dots again, smaller and turned.");
    };
    const place = () => {
      const w = 110, h = 85, c = [320, 230];
      dots = sprinkle(random, 26, [c[0] - w, c[0] + w], [c[1] - h, c[1] + h]);
      const near = [c[0] + 60 * (random() - 0.5), c[1] + 50 * (random() - 0.5)];
      m = kind === "over" ? X.glide(near, Math.PI * (0.1 + 0.8 * random()), 70 + 40 * random()) : X.turn(near, X.rad(80 + 40 * random()));
      shown = 0;
      steps.set(0, true);
      draw();
    };
    const steps = choice([[0, "Only the dots"], [1, "Join them"], [2, "Mark the middles"]], 0, (v) => ((shown = v), draw()));
    box.append(says, steps, choice([["over", "Copy turned over"], ["turn", "Copy turned"]], kind, (v) => ((kind = v), place())), buttons([["Lay it down again", place]]));
    place();
  },

  treasure(box) {
    const svg = used(box, "0 0 640 560", "The island with an oak, a pine and a palm"), says = line(), oak = [215, 330], pine = [425, 330];
    let palm = [330, 455], dug = false, pulled = 0;
    S("path", { d: "M70 250C95 90 260 25 380 45S600 120 598 290 520 525 350 535 45 420 70 250z", class: "land" }, svg);
    const under = group(svg);
    const tree = ([x, y], name) => {
      dot(svg, [x, y], 15, "tree");
      word(svg, [x, y + 38], name, "tag mid");
    };
    tree(oak, "oak"), tree(pine, "pine");
    const g = grip(svg, { label: () => "The palm", cls: "palm", step: 10, at: () => palm, to: (p) => ((palm = inside(p, 640, 560, 24)), pulled++, draw()) });
    word(g, [0, -20], "palm", "tag mid tag--you");
    const draw = () => {
      under.replaceChildren();
      g.draw();
      if (!dug) return say(says, "Pull the palm to where you think it stood. Then follow the paper.");
      const { one, two, gold } = X.island(oak, pine, palm);
      seg(under, palm, oak, "way"), seg(under, oak, one, "way"), seg(under, palm, pine, "way way--two"), seg(under, pine, two, "way way--two");
      seg(under, one, two, "thread");
      for (const p of [one, two]) S("rect", { x: p[0] - 6, y: p[1] - 6, width: 12, height: 12, class: "stake" }, under);
      const [x, y] = gold;
      S("path", { d: `M${x - 12} ${y - 12}l24 24m0-24l-24 24`, class: "gold" }, under);
      say(says, pulled < 2 ? "The two squares are the stakes, and the cross is the middle between them. Now pull the palm." : "The stakes move with the palm. The cross stays.");
    };
    box.append(says, buttons([["Follow the paper", () => ((dug = true), (pulled = 0), draw())], ["Take everything away", () => ((dug = false), draw())]]));
    draw();
  },

  thirds(box) {
    const svg = used(box, "0 0 640 470", "A triangle, the thirds of its angles, and a small triangle"), says = line(), at = [[90, 410], [570, 380], [250, 60]];
    const under = group(svg);
    const grips = at.map((_, i) =>
      grip(svg, {
        label: () => `Corner ${"ABC"[i]}`, cls: "corner", step: 10, at: () => at[i],
        to: (p) => {
          const q = inside(p, 640, 470), o = at.map((x, k) => (k === i ? q : x));
          const area = (o[1][0] - o[0][0]) * (o[2][1] - o[0][1]) - (o[1][1] - o[0][1]) * (o[2][0] - o[0][0]);
          if (Math.abs(area) < 9000) return;
          at[i] = q;
          draw();
        },
      }),
    );
    const draw = () => {
      const three = X.thirds(...at), side = three.map((p, i) => X.dist(p, three[(i + 1) % 3]));
      under.replaceChildren();
      poly(under, at, "big");
      at.forEach((A, i) => {
        seg(under, A, three[i], "third"), seg(under, A, three[(i + 2) % 3], "third"); // beside AB and beside CA
      });
      poly(under, three, "small");
      grips.forEach((g) => g.draw());
      const d = (u, v) => X.dist(at[u], at[v]).toFixed(0);
      say(says, `The sides of the large triangle: $${d(0, 1)}$, $${d(1, 2)}$, $${d(2, 0)}$. Of the small one: $${side.map((s) => s.toFixed(1)).join("$, $")}$.`);
    };
    box.append(says);
    draw();
  },

  rods(box) {
    let many2 = false, folded = [false, false];
    const svg = used(box, "0 0 640 420", "Rods of length 1 in triangles"), says = line(), u = 190, O = [320, 385];
    const at = ([x, y]) => [O[0] + u * x, O[1] - u * y];
    const flip = (i) => {
      folded[i] = !folded[i];
      draw();
      svg.querySelector(`[data-far="${i}"]`).focus();
    };
    const draw = () => {
      svg.replaceChildren();
      const dirs = many2 ? [Math.PI / 2 + X.lean / 2, Math.PI / 2 - X.lean / 2] : [Math.PI / 2];
      const all = dirs.map((d, i) => X.rhombus([0, 0], d, folded[i]));
      for (const { sides: [a, b], far } of all) for (const [p, q] of [[[0, 0], a], [[0, 0], b], [a, b], [a, far], [b, far]]) seg(svg, at(p), at(q), "rod");
      const gap = many2 ? X.dist(all[0].far, all[1].far) : null, good = many2 && Math.abs(gap - 1) < 1e-9;
      if (many2) seg(svg, at(all[0].far), at(all[1].far), good ? "rod rod--last" : "rod rod--broken");
      for (const { sides } of all) for (const p of sides) dot(svg, at(p), 6, "ink");
      dot(svg, at([0, 0]), 9, "ink");
      word(svg, [O[0] + 14, O[1] + 26], "X", "tag");
      all.forEach(({ far }, i) => {
        const [x, y] = at(far), g = group(svg, { "data-far": i });
        dot(g, [x + (folded[i] ? (i ? 22 : -22) : 0), y - (folded[i] ? 18 : 0)], 13, "far");
        word(g, [x + (folded[i] ? (i ? 44 : -44) : i ? 26 : -26), y - (folded[i] ? 18 : 6)], "YZ"[i], "tag mid");
        press(g, `Fold the corner ${"YZ"[i]}`, () => flip(i));
      });
      say(says, !many2 ? (folded[0] ? "Folded. $Y$ lies on $X$, and every rod still has the length $1$." : "Flat. The distance from $X$ to $Y$ is $\\sqrt3$.") : good ? "All eleven rods have the length $1$." : `The rod from $Y$ to $Z$ would have to be $${gap < 1e-9 ? "0" : "\\sqrt3"}$ long. This cannot be.`);
    };
    box.append(says, choice([[false, "Two triangles"], [true, "Two such pairs, and one more rod"]], false, (v) => ((many2 = v), (folded = [false, false]), draw())));
    draw();
  },

  screw(box) {
    let phi = 25, d = 0.22, times = 1;
    const svg = picture(box, "0 0 640 520", "Two lines in space, and a body that is moved by half turns"), says = line();
    const see = 0.32, U = 135; // looked at a little from above
    const at = ([x, y, z]) => [320 + U * x, 430 - U * (z * Math.cos(see) + y * Math.sin(see))], back = ([, y]) => y;
    const body = [[1.05, 0, 0], [1.35, 0.1, 0], [1.05, 0.1, 0.24]];
    const draw = () => {
      svg.replaceChildren();
      const t = X.rad(phi), first = X.half(0.5, 0), second = X.half(0.5 + d, t), out = [];
      let now = body;
      out.push([now, "body body--now"]);
      for (let i = 0; i < times; i++) {
        const mid = now.map(first);
        if (i === times - 1) out.push([mid, "body body--mid"]);
        now = mid.map(second);
        out.push([now, "body"]);
      }
      const rail = (h, a, cls, name) => {
        const p = [1.6 * Math.cos(a), 1.6 * Math.sin(a), h], q = [-p[0], -p[1], h];
        seg(svg, at(p), at(q), cls);
        word(svg, [at(p)[0] + 10, at(p)[1] + 5], name, "tag");
      };
      seg(svg, at([0, 0, -0.35]), at([0, 0, 3]), "axis");
      rail(0.5, 0, "rail", "first"), rail(0.5 + d, t, "rail rail--two", "second");
      out.sort((a, b) => back(b[0][0]) - back(a[0][0]));
      for (const [tri, cls] of out) poly(svg, tri.map(at), `${cls}${back(tri[0]) > 0 ? " body--back" : ""}`);
      say(says, `The angle between the two lines is $${phi}^\\circ$. ${times === 1 ? "Both half turns have been made once." : `Both half turns have been made, one after the other, $${times}$ times.`} The pale body is where it lies between the last two.`);
    };
    box.append(says, slider("Angle", 0, 90, 5, phi, (v) => ((phi = v), draw())), slider("Distance", 0, 0.4, 0.02, d, (v) => ((d = v), draw())), buttons([["Both once more", () => ((times = Math.min(12, times + 1)), draw())], ["Begin again", () => ((times = 1), draw())]]));
    draw();
  },

  bag(box) {
    let on = [];
    const kinds = new Set(), svg = used(box, "0 0 640 380", "Nine crossings of a grid, of which four can be chosen"), says = line(), at = ([x, y]) => [120 + 130 * x, 320 - 130 * y];
    const under = group(svg), right = group(svg);
    for (let i = 0; i < 3; i++) seg(under, at([i, 0]), at([i, 2]), "grid"), seg(under, at([0, i]), at([2, i]), "grid");
    const threads = group(svg);
    const spots = [0, 1, 2].flatMap((y) =>
      [0, 1, 2].map((x) => {
        const g = group(svg);
        dot(g, at([x, y]), 17, "spot");
        press(g, `Crossing ${x}, ${y}`, () => {
          const had = on.findIndex((p) => p[0] === x && p[1] === y);
          if (had >= 0) on.splice(had, 1);
          else if (on.length < 4) on.push([x, y]);
          else return say(says, "There are four points already. Take one away first.");
          draw();
        });
        return [g, x, y];
      }),
    );
    const draw = () => {
      threads.replaceChildren(), right.replaceChildren();
      on.forEach((p, i) => on.slice(0, i).forEach((q) => seg(threads, at(p), at(q), "thread")));
      for (const [g, x, y] of spots) g.classList.toggle("in", on.some((p) => p[0] === x && p[1] === y));
      const have = X.squares(on), rest = [...X.wanted];
      for (const s of have) if (rest.includes(s)) rest.splice(rest.indexOf(s), 1);
      const names = (l) => l.map((s) => `$${X.root(s)}$`).join(", ");
      if (on.length < 4) return say(says, `${have.length ? `Distances so far: ${names(have)}.` : "Choose four crossings."} Wanted: ${names(X.wanted)}.`);
      const good = !rest.length;
      if (good) kinds.add(X.shares(on));
      say(says, good ? `The list is right. ${kinds.size === 2 ? "You have found both kinds of figures." : "But there is another figure with the same list, and no motion takes it to this one."}` : `Your distances: ${names(have)}. Wanted: ${names(X.wanted)}.`);
    };
    box.append(says, buttons([["Take all away", () => ((on = []), draw())]]));
    draw();
  },
};
