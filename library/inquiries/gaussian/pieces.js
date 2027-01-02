import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
/** The lines of the net of z through the window |x|, |y| <= R in units; u pixels for a unit, middle at (cx, cy). */
function squares(z, R, u, cx, cy, parent, cls) {
  const L = 2 * R + 2, n = m.area(z), K = Math.ceil((2 * R) / Math.sqrt(n)) + 1, w = [-z[1], z[0]], t = L / Math.sqrt(n);
  for (let k = -K; k <= K; k++) for (const [p, q] of [[z, w], [w, z]]) S("line", { x1: cx + u * (k * p[0] - t * q[0]), y1: cy - u * (k * p[1] - t * q[1]), x2: cx + u * (k * p[0] + t * q[0]), y2: cy - u * (k * p[1] + t * q[1]), class: cls }, parent);
}

export const pieces = {
  net(box) {
    let z = null;
    const R = 7, u = 34, says = line(), art = picture(box, "0 0 510 510", "Dots, and the pattern that one dot makes"), lines = S("g", {}, art), dots = [];
    for (let y = R; y >= -R; y--) for (let x = -R; x <= R; x++) {
      const g = S("g", {}, art), at = { cx: 255 + u * x, cy: 255 - u * y };
      S("circle", { ...at, r: 16, class: "net__touch" }, g), S("circle", { ...at, r: 5.5, class: "net__dot" }, g);
      if (x || y) press(g, `The dot ${x}, ${y}`, () => ((z = [x, y]), draw()));
      dots.push([[x, y], g]);
    }
    const draw = () => {
      lines.replaceChildren();
      if (z) squares(z, R, u, 255, 255, lines, "net__line");
      dots.forEach(([p, g]) => { g.classList.toggle("is-on", z ? m.inNet(p, z) : !p[0] && !p[1]); g.classList.toggle("is-chosen", !!z && p[0] === z[0] && p[1] === z[1]); });
      say(says, m.netSays(z));
    };
    box.prepend(says);
    draw();
  },

  all(box) {
    let n = 5;
    const says = line(), art = picture(box, "0 0 660 340", "All nets with one dot in n");
    const draw = () => {
      art.replaceChildren();
      const list = m.nets(n), k = Math.max(1, list.length), size = Math.min(320, 640 / k - 12), R = 8, u = size / (2 * R + 1);
      list.forEach((z, i) => {
        const cx = 330 + (i - (k - 1) / 2) * (size + 12), cy = 170, id = `all-${i}`;
        const clip = S("clipPath", { id }, art); S("rect", { x: cx - size / 2, y: cy - size / 2, width: size, height: size, rx: 6 }, clip);
        const g = S("g", { "clip-path": `url(#${id})` }, art);
        S("rect", { x: cx - size / 2, y: cy - size / 2, width: size, height: size, class: "all__paper" }, g);
        squares(z, R, u, cx, cy, g, "net__line");
        for (let x = -R; x <= R; x++) for (let y = -R; y <= R; y++) { const on = m.inNet([x, y], z); S("circle", { cx: cx + u * x, cy: cy - u * y, r: on ? u * 0.3 : u * 0.1, class: on ? "all__on" : "all__off" }, g); }
      });
      if (!list.length) text({ x: 330, y: 182, class: "all__none" }, "none", art);
      say(says, m.allSays(n));
    };
    box.prepend(slider("One dot in", 1, 65, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  circle(box) {
    let r = 4;
    const says = line(), art = picture(box, "0 0 440 440", "The dots in a circle"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const u = Math.min(205 / (r + 0.5), 28);
      S("circle", { cx: 220, cy: 220, r: u * r, class: "circle__rim" }, g);
      for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++) if (x * x + y * y <= r * r) S("rect", { x: 220 + u * (x - 0.5) + 0.5, y: 220 - u * (y + 0.5) + 0.5, width: u - 1, height: u - 1, class: x > 0 && y >= 0 ? "circle__cell is-quarter" : "circle__cell" }, g);
      for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++) if (x * x + y * y <= r * r) S("circle", { cx: 220 + u * x, cy: 220 - u * y, r: Math.max(1.2, u * 0.14), class: "circle__dot" }, g);
      say(says, m.circleSays(r));
    };
    box.prepend(slider("How far", 1, 30, 1, r, (v) => ((r = v), draw())), says);
    draw();
  },

  lamps(box) {
    const digits = Array(8).fill(0), says = line(), row = el('<div class="lamps"></div>'), art = picture(box, "0 0 560 500", "The dot that belongs to the digits"), g = S("g", {}, art), u = 26, at = ([x, y]) => [336 + u * x, 226 - u * y];
    for (let x = -12; x <= 8; x++) for (let y = -10; y <= 8; y++) { const [cx, cy] = at([x, y]); S("circle", { cx, cy, r: x || y ? 2.5 : 6, class: "lamps__dot" }, g); }
    const way = S("g", {}, art);
    const keys = digits.map((_, j) => { const k = 7 - j, b = el(`<button type="button" aria-pressed="false"><b>0</b><span>${inline(`$${m.show(m.power(k))}$`)}</span></button>`); b.addEventListener("click", () => { digits[k] = 1 - digits[k]; draw(); }); row.append(b); return [b, k]; });
    const draw = () => {
      way.replaceChildren();
      let z = [0, 0];
      for (let k = 7; k >= 0; k--) if (digits[k]) { const w = m.plus(z, m.power(k)), [x1, y1] = at(z), [x2, y2] = at(w); S("line", { x1, y1, x2, y2, class: "lamps__way" }, way); S("circle", { cx: x2, cy: y2, r: 5, class: "lamps__step" }, way); z = w; }
      const [cx, cy] = at(z); S("circle", { cx, cy, r: 11, class: "lamps__here" }, way);
      keys.forEach(([b, k]) => { b.setAttribute("aria-pressed", String(!!digits[k])); b.firstChild.textContent = digits[k]; });
      say(says, m.lampSays(digits));
    };
    box.prepend(row, says);
    draw();
  },

  dragon(box) {
    let k = 3, copies = false;
    const says = line(), art = picture(box, "0 0 600 520", "All dots with few digits, as small squares"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const s = m.dragon(k), xs = s.map((p) => p[0]), ys = s.map((p) => p[1]), lo = [Math.min(...xs), Math.min(...ys)], hi = [Math.max(...xs), Math.max(...ys)];
      const wide = copies ? 1.9 : 1, u = Math.min(560 / ((hi[0] - lo[0] + 1) * wide), 480 / ((hi[1] - lo[1] + 1) * wide), 60), mx = (lo[0] + hi[0]) / 2, my = (lo[1] + hi[1]) / 2;
      const b = m.power(k), c = [-b[1], b[0]], path = (o) => s.map(([x, y]) => `M${(300 + u * (x + o[0] - mx - 0.5)).toFixed(1)} ${(260 - u * (y + o[1] - my + 0.5)).toFixed(1)}h${u.toFixed(2)}v${u.toFixed(2)}h${(-u).toFixed(2)}z`).join("");
      if (copies) for (let i = -2; i <= 2; i++) for (let j = -2; j <= 2; j++) if (i || j) { const o = m.plus([i * b[0], i * b[1]], [j * c[0], j * c[1]]); S("path", { d: path(o), class: `dragon__copy is-${(((i + 2 * j) % 4) + 4) % 4}` }, g); }
      S("path", { d: path([0, 0]), class: "dragon__self" }, g);
      S("circle", { cx: 300 - u * mx, cy: 260 + u * my, r: Math.max(3, Math.min(u * 0.2, 9)), class: "dragon__zero" }, g);
      say(says, m.dragonSays(k, copies));
    };
    box.prepend(slider("Digits", 0, 11, 1, k, (v) => ((k = v), draw())), choice([[false, "Alone"], [true, "With its copies"]], copies, (v) => ((copies = v), draw())), says);
    draw();
  },

  mail(box) {
    let k = 0, place = null, push = null;
    const says = line(), art = picture(box, "0 0 720 260", "Three signs of a message, each a dot in a diamond"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const { got } = m.MAIL[k];
      got.forEach((h, j) => {
        const cx = 120 + 240 * j, cy = 130;
        for (const d of m.DIAMOND) {
          const on = m.hour(d) === h, x = cx + 44 * d[0], y = cy - 44 * d[1];
          S("circle", { cx: x, cy: y, r: 20, class: `mail__dot${on ? " is-on" : ""}` }, g);
          text({ x, y: y + 7, class: `mail__num${on ? " is-on" : ""}` }, m.hour(d), g);
        }
      });
      say(says, m.mailSays(k, place, push));
    };
    const where = choice([[0, "Sign 1"], [1, "Sign 2"], [2, "Sign 3"]], null, (v) => ((place = v), draw())), how = choice(m.ARROWS.map((w, i) => [i, `pushed ${w}`]), null, (v) => ((push = v), draw()));
    box.prepend(buttons([["Another message", () => { k = (k + 1) % m.MAIL.length; draw(); }]]), says);
    box.append(where, how);
    draw();
  },

  shell(box) {
    let s = m.SHELLS[3];
    const says = line(), art = picture(box, "0 0 600 420", "A large triangle on triangle paper"), g = S("g", {}, art), H = Math.sqrt(3) / 2;
    const draw = () => {
      g.replaceChildren();
      const [h, k] = s, A = [0, 0], B = [h, k], C = [-k, h + k]; // a sixth of a turn sends (h, k) to (-k, h + k)
      const flat = ([x, y]) => [x + y / 2, y * H], mid = [0, 1].map((i) => (flat(A)[i] + flat(B)[i] + flat(C)[i]) / 3), u = Math.min(78, 290 / Math.sqrt(m.T(s)));
      const at = (p) => { const [x, y] = flat(p); return [300 + u * (x - mid[0]), 225 - u * (y - mid[1])]; }, N = 14;
      for (let i = -N; i <= N; i++) for (const [p, q] of [[[i, -N], [i, N]], [[-N, i], [N, i]], [[i - N, N], [i + N, -N]]]) { const [x1, y1] = at(p), [x2, y2] = at(q); S("line", { x1, y1, x2, y2, class: "shell__paper" }, g); }
      S("path", { d: `M${[A, B, C].map((p) => at(p).join(" ")).join("L")}Z`, class: "shell__face" }, g);
      const c = [h, 0], way = [A, c, B].map(at); S("path", { d: `M${way.map((p) => p.join(" ")).join("L")}`, class: "shell__way" }, g);
      for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) { const [cx, cy] = at([x, y]); if (cx > -9 && cx < 609 && cy > -9 && cy < 429) S("circle", { cx, cy, r: [A, B, C].some((p) => p[0] === x && p[1] === y) ? 9 : 4, class: [A, B, C].some((p) => p[0] === x && p[1] === y) ? "shell__corner" : "shell__dot" }, g); }
      say(says, m.shellSays(s));
    };
    box.prepend(choice(m.SHELLS.map((v) => [v, `$${v[0]}, ${v[1]}$`]), s, (v) => ((s = v), draw())), says);
    draw();
  },
};
