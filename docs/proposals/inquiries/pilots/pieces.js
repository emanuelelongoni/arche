// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el } from "./kit.js";
import * as X from "./math.js";

const NS = "http://www.w3.org/2000/svg";
const S = (tag, at = {}, parent) => {
  const n = document.createElementNS(NS, tag);
  for (const k in at) n.setAttribute(k, at[k]);
  parent?.append(n);
  return n;
};
const picture = (box, view, label) => S("svg", { viewBox: view, role: "img", "aria-label": label }, box);
const line = () => el('<p class="says" aria-live="polite"></p>');
/** A row of buttons: [text, action]. */
const buttons = (list) => {
  const row = el('<div class="buttons"></div>');
  for (const [text, act] of list) {
    const b = el(`<button type="button">${inline(text)}</button>`);
    b.addEventListener("click", act);
    row.append(b);
  }
  return row;
};
/** One of several: [value, text]. */
const choice = (list, first, act) => {
  const row = buttons(list.map(([v, text]) => [text, () => set(v)]));
  const set = (v, quiet) => {
    [...row.children].forEach((b, i) => b.setAttribute("aria-pressed", list[i][0] === v));
    if (!quiet) act(v);
  };
  set(first, true);
  row.set = set;
  return row;
};
const slider = (label, min, max, step, value, act) => {
  const s = el(`<label class="slider"><span>${inline(label)}</span><input type="range" min="${min}" max="${max}" step="${step}" value="${value}"></label>`);
  s.querySelector("input").addEventListener("input", (e) => act(+e.target.value));
  return s;
};
/** Something drawn that can be pressed, with the keyboard too. */
const press = (node, label, act) => {
  node.setAttribute("role", "button");
  node.setAttribute("tabindex", "0");
  node.setAttribute("aria-label", label);
  node.classList.add("press");
  node.addEventListener("click", act);
  node.addEventListener("keydown", (e) => {
    if (e.key === "Enter" || e.key === " ") {
      e.preventDefault();
      act();
    }
  });
};
const num = (x, d = 10) => (Math.abs(x) >= 1e6 ? x.toExponential(3) : x.toFixed(d)).replace("-", "−");
const group = (parent, at) => S("g", at, parent);

export const pieces = {
  pairs(box) {
    const at = [[60, 60], [150, 36], [250, 70], [350, 40], [450, 66], [540, 40], [100, 130], [205, 150], [310, 135], [415, 150], [515, 130], [160, 215], [370, 215]];
    let mate = at.map(() => -1);
    let first = -1;
    let hidden = false;
    const svg = picture(box, "0 0 600 250", "Thirteen points");
    svg.removeAttribute("role");
    const lines = group(svg);
    const dots = at.map(([x, y], i) => {
      const c = S("circle", { cx: x, cy: y, r: 15, class: "dot" }, svg);
      press(c, `Point ${i + 1}`, () => {
        if (hidden) return;
        if (mate[i] >= 0) (mate[mate[i]] = -1), (mate[i] = -1), (first = -1);
        else if (first < 0) first = i;
        else if (first === i) first = -1;
        else (mate[i] = first), (mate[first] = i), (first = -1);
        draw();
      });
      return c;
    });
    const says = line();
    const door = buttons([["Open the door", () => ((hidden = false), draw())]]);
    const draw = () => {
      lines.replaceChildren();
      mate.forEach((j, i) => j > i && !hidden && S("line", { x1: at[i][0], y1: at[i][1], x2: at[j][0], y2: at[j][1], class: "tie" }, lines));
      dots.forEach((c, i) => c.setAttribute("class", `press dot${i === first ? " dot--now" : !hidden && mate[i] >= 0 ? " dot--tied" : ""}`));
      const alone = mate.filter((j) => j < 0).length;
      door.hidden = !hidden;
      says.textContent = hidden ? "Somebody has joined them in a closed room. Nobody has two partners. What do you know?" : `${13 - alone} have a partner. ${alone} ${alone === 1 ? "is" : "are"} left over.`;
    };
    box.append(
      el("<figcaption>Press two points to join them. Press a joined point to part them again.</figcaption>"),
      says,
      door,
      buttons([
        ["Let somebody else do it", () => {
          mate = at.map(() => -1);
          const order = at.map((_, i) => i).sort(() => Math.random() - 0.5);
          const n = 1 + Math.floor(Math.random() * 6);
          for (let k = 0; k < n; k++) (mate[order[2 * k]] = order[2 * k + 1]), (mate[order[2 * k + 1]] = order[2 * k]);
          first = -1;
          hidden = true;
          draw();
        }],
        ["Begin again", () => ((mate = at.map(() => -1)), (first = -1), (hidden = false), draw())],
      ]),
    );
    draw();
  },

  windmill(box) {
    let p = 29, all, now, dir, been, bare = false, walking = 0;
    const pick = el(`<label class="pick"><span>${inline("$x^2+4yz=$")}</span><select>${[13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 229, 21, 45, 65].map((n) => `<option${n === p ? " selected" : ""}>${n}</option>`).join("")}</select></label>`);
    const svg = picture(box, "-10 -10 20 20", "A windmill");
    const says = line();
    const list = el('<div class="mills"></div>');
    const mill = (to, t, m, cls) => X.parts(t, m).forEach(([a, b, w, h], i) => S("rect", { x: a, y: -b - h, width: w, height: h, class: `${i ? "sail" : "core"} ${cls}` }, to));
    const reach = ([x, y, z]) => Math.max(x / 2 + z, y - x / 2);
    const id = (t) => t.join();
    const draw = () => {
      const r = Math.max(...all.map(reach)) > 14 ? reach(now) * 1.06 : Math.max(...all.map(reach)) * 1.06;
      svg.setAttribute("viewBox", `${-r} ${-r} ${2 * r} ${2 * r}`);
      svg.replaceChildren();
      if (bare) {
        const g = group(svg, { class: "bare" });
        mill(g, now, dir, "rim");
        mill(g, now, dir, "flesh");
      } else mill(svg, now, dir, "");
      const [x, y, z] = now;
      const a = X.same(X.swap(now), now), b = X.same(X.recut(now), now);
      const sq = a ? ` So $${p} = ${x}^2 + ${2 * y}^2$.` : "";
      says.innerHTML = inline(`$(x,y,z) = (${now})$, and $${p} = ${x}^2 + 4\\cdot${y}\\cdot${z}$.${a ? ` "Swap" leaves this one alone.${sq}` : ""}${b ? ' "Recut" leaves this one alone.' : ""}`);
      [...list.children].forEach((n, i) => {
        n.classList.toggle("been", been.has(id(all[i])));
        n.setAttribute("aria-pressed", X.same(all[i], now));
      });
      count.innerHTML = inline(`There are ${all.length} windmills for $${p}$.${been.size > 1 ? ` You have been to ${been.size}.` : ""}`);
    };
    const go = (t, m = dir) => {
      now = t;
      dir = m;
      been.add(id(t));
      draw();
    };
    const doSwap = () => go(X.swap(now));
    const doRecut = () => go(X.recut(now), X.turns(now) ? -dir : dir);
    const count = el('<p class="says"></p>');
    const load = (n) => {
      walking++;
      p = n;
      all = X.windmills(p);
      now = all.find((t) => t[0] === 3) ?? all[0];
      dir = 1;
      been = new Set([id(now)]);
      list.replaceChildren(
        ...all.map((t) => {
          const b = el(`<button type="button" aria-label="${t}"></button>`);
          const r = reach(t) * 1.05;
          mill(S("svg", { viewBox: `${-r} ${-r} ${2 * r} ${2 * r}`, "aria-hidden": "true" }, b), t, 1, "");
          b.addEventListener("click", () => (walking++, go(t, 1)));
          return b;
        }),
      );
      draw();
    };
    const walk = async () => {
      const me = ++walking;
      now = [1, 1, (p - 1) / 4];
      been = new Set([id(now)]);
      dir = 1;
      draw();
      for (let k = 0; ; k++) {
        await new Promise((r) => setTimeout(r, been.size > 20 ? 220 : 480));
        if (me !== walking || !box.isConnected) return;
        const next = k % 2 ? X.recut(now) : X.swap(now);
        if (X.same(next, now)) return;
        k % 2 ? doRecut() : doSwap();
      }
    };
    pick.querySelector("select").addEventListener("change", (e) => load(+e.target.value));
    const side = el("<div></div>");
    const row = buttons([["Swap", () => (walking++, doSwap())], ["Recut", () => (walking++, doRecut())], ["Walk", walk], ["Only the outline", () => ((bare = !bare), row.lastChild.setAttribute("aria-pressed", bare), draw())]]);
    side.append(pick, says, row, count, list);
    box.append(side);
    load(p);
  },

  sperner(box) {
    const n = 6, { points, cells } = X.triangle(n);
    const at = ([i, j]) => [300 + (j - i) * 46, 30 + (n - (n - i - j)) * 78];
    const k = (p) => p.join();
    let lab = {}, way = null, turn = -1;
    const svg = picture(box, "0 0 600 540", "A triangle cut into small ones, with labels");
    svg.removeAttribute("role");
    const under = group(svg), over = group(svg), dots = group(svg);
    const says = line();
    const draw = () => {
      under.replaceChildren();
      over.replaceChildren();
      dots.replaceChildren();
      const ends = cells.filter((c) => X.full(c, lab));
      for (const c of cells) S("polygon", { points: c.map((p) => at(p).join()).join(" "), class: `cell${X.full(c, lab) ? " cell--full" : ""}` }, under);
      if (way) {
        const mid = way.passed.map(([a, b]) => at(a).map((v, i) => (v + at(b)[i]) / 2));
        const f = mid[0];
        const pts = [[f[0], f[1] + 40], ...mid];
        if (way.end) pts.push([0, 1].map((i) => way.end.reduce((s, p) => s + at(p)[i], 0) / 3));
        else pts.push([mid[mid.length - 1][0], mid[mid.length - 1][1] + 40]);
        S("polyline", { points: pts.map((p) => p.join()).join(" "), class: "way" }, over);
      }
      for (const p of points) {
        const [x, y] = at(p), may = X.allowed(p, n), v = lab[k(p)];
        const g = group(dots, { class: `lab lab--${v}` });
        S("circle", { cx: x, cy: y, r: 17 }, g);
        S("text", { x, y: y + 6 }, g).textContent = v;
        if (may.length > 1)
          press(g, `Label ${v}, change it`, () => {
            lab[k(p)] = may[(may.indexOf(v) + 1) % may.length];
            way = null;
            draw();
            dots.children[points.indexOf(p)].focus();
          });
      }
      const out = X.outer(n, lab).length;
      says.textContent = `${ends.length} small ${ends.length === 1 ? "triangle has" : "triangles have"} all three labels.${way ? ` ${out} outer ${out === 1 ? "door" : "doors"}. This walk ${way.end ? "ends in such a triangle" : "comes out again"}.` : ""}`;
    };
    const fresh = () => {
      for (const p of points) {
        const may = X.allowed(p, n);
        lab[k(p)] = may[Math.floor(Math.random() * may.length)];
      }
      way = null;
      turn = -1;
      draw();
    };
    box.append(
      el("<figcaption>Press a point to change its label. The corners are fixed.</figcaption>"),
      says,
      buttons([
        ["New labels", fresh],
        ["Walk in by the next door", () => {
          const out = X.outer(n, lab);
          turn = (turn + 1) % out.length;
          way = X.corridor(out[turn], cells, lab);
          draw();
        }],
      ]),
    );
    fresh();
  },

  lollipop(box) {
    const at = [[60, 60], [440, 60], [440, 440], [60, 440], [170, 170], [330, 170], [330, 330], [170, 330]];
    const names = "uvabcdfg";
    const begin = [0, 1, 2, 3, 7, 6, 5, 4];
    let path = begin, came = null, found = [];
    const svg = picture(box, "20 20 460 460", "The cube as a net of eight towns");
    const says = line();
    const row = el('<div class="buttons"></div>');
    const got = el('<div class="trips"></div>');
    const road = (to, a, b, cls) => S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: cls }, to);
    const tripKey = (p) => p.map((v, i) => [v, p[(i + 1) % 8]].sort().join("")).sort().join();
    const draw = () => {
      svg.replaceChildren();
      X.cube.forEach((r, a) => r.forEach((b) => a < b && road(svg, a, b, "road")));
      path.forEach((v, i) => i && road(svg, path[i - 1], v, i === 1 ? "road road--fixed" : "road road--on"));
      const { trip, doors } = X.ends(path);
      if (trip) {
        road(svg, path[7], path[0], "road road--close");
        if (!found.some((f) => tripKey(f) === tripKey(path))) {
          found.push(path);
          const s = S("svg", { viewBox: "20 20 460 460", "aria-hidden": "true" }, got);
          path.forEach((v, i) => road(s, v, path[(i + 1) % 8], "road road--on"));
        }
      }
      at.forEach(([x, y], i) => {
        S("circle", { cx: x, cy: y, r: 19, class: `town${i === path[7] ? " town--end" : ""}` }, svg);
        S("text", { x, y: y + 7, class: "town__n" }, svg).textContent = names[i];
      });
      says.innerHTML = `The path ends in <i>${names[path[7]]}</i>. ${trip ? "A free road leads back to <i>u</i>, so there is a round trip. " : ""}${doors.length === 1 ? "One door." : "Two doors."}`;
      row.replaceChildren(
        ...doors.map((d) => {
          const back = came && d.path.join() === came.join();
          const b = el(`<button type="button">${back ? "Back over" : "Take the road to"} <i>${names[d.x]}</i></button>`);
          b.addEventListener("click", () => ((came = path), (path = d.path), draw()));
          return b;
        }),
      );
    };
    const side = el("<div></div>");
    side.append(says, row, el(`<p class="quiet">Round trips over the road from <i>u</i> to <i>v</i> that you have met:</p>`), got);
    box.append(side);
    draw();
  },

  beads(box) {
    let n = 4, k = 2;
    const field = el('<div class="lots"></div>');
    const says = line();
    const colours = choice([[2, "2 colours"], [3, "3 colours"]], k, (v) => ((k = v), v === 3 && n > 5 && ((n = 5), lengths.set(5, true)), draw()));
    const lengths = choice([2, 3, 4, 5, 6, 7].map((v) => [v, `${v}`]), n, (v) => ((n = v), v > 5 && k === 3 && ((k = 2), colours.set(2, true)), draw()));
    const draw = () => {
      const all = X.lots(n, k).sort((a, b) => a.length - b.length);
      field.replaceChildren(...all.map((lot) => el(`<div class="lot lot--${lot.length === n ? "full" : lot.length === 1 ? "one" : "short"}">${lot.map((w) => `<span>${[...w].map((c) => `<i class="c${c}"></i>`).join("")}</span>`).join("")}</div>`)));
      const sizes = {};
      for (const l of all) sizes[l.length] = (sizes[l.length] ?? 0) + 1;
      says.innerHTML = inline(`$${k}^${n} = ${k ** n}$ words. ${Object.entries(sizes).map(([s, c]) => `${c} ${c === 1 ? "lot" : "lots"} of ${s}`).join(", ")}.`);
    };
    const a = el('<div class="set"><span>Length</span></div>'), b = el('<div class="set"><span>Colours</span></div>');
    a.append(lengths);
    b.append(colours);
    box.append(a, b, says, field);
    draw();
  },

  rings(box) {
    const groups = {
      s3: ["6 symmetries of a triangle", X.group([[1, 2, 0], [1, 0, 2]])],
      a4: ["12 rotations of a tetrahedron", X.group([[1, 2, 0, 3], [1, 0, 3, 2]])],
      c7: ["7 rotations of a heptagon", X.group([[1, 2, 3, 4, 5, 6, 0]])],
    };
    let g, on = null;
    const grid = el('<div class="grid"></div>');
    const says = line();
    const third = (x, y) => g.inv[g.mul[x][y]];
    const draw = () => {
      const m = g.names.length;
      grid.style.setProperty("--m", m);
      let alone = 0;
      const hit = on ? [on, [on[1], third(...on)], [third(...on), on[0]]].map((c) => c.join()) : [];
      const cells = [];
      for (let x = 0; x < m; x++)
        for (let y = 0; y < m; y++) {
          const z = third(x, y), one = x === y && y === z;
          alone += one;
          const b = el(`<button type="button" class="${one ? "one" : ""}${hit.includes(`${x},${y}`) ? " hit" : ""}" aria-label="${g.names[x]}, ${g.names[y]}, ${g.names[z]}"></button>`);
          b.addEventListener("click", () => {
            on = [x, y];
            draw();
            grid.children[x * m + y].focus();
          });
          cells.push(b);
        }
      grid.replaceChildren(...cells);
      const name = (i) => g.names[i];
      says.innerHTML = `${m * m} rings, ${alone} alone, ${(m * m - alone) / 3} lots of three.${on ? ` Chosen: ${on[0] === on[1] && on[1] === third(...on) ? `(${name(on[0])}, ${name(on[0])}, ${name(on[0])}), which stays the same when it is turned.` : `(${name(on[0])}, ${name(on[1])}, ${name(third(...on))}), with the two others of its lot.`}` : ""}`;
    };
    const pick = choice(Object.entries(groups).map(([k, v]) => [k, v[0]]), "s3", (k) => ((g = groups[k][1]), (on = null), draw()));
    g = groups.s3[1];
    box.append(el(`<figcaption>Each cell is a ring ${inline("$(x,y,z)$")} with ${inline("$xyz=e$")}: the row is ${inline("$x$")}, the column is ${inline("$y$")}, and ${inline("$z$")} is forced. Black ones are alone. Press a cell to see its lot.</figcaption>`), pick, grid, says);
    draw();
  },

  lots(box) {
    const cases = [[9, 20], [6, 5], [15, 7], [15, 8], [8, 21]];
    let [order, size] = cases[0], use = {};
    const field = el('<div class="points"></div>'), set = el("<div></div>"), says = line();
    const divisors = () => Array.from({ length: order }, (_, i) => i + 1).filter((d) => d > 1 && order % d === 0);
    const draw = () => {
      const used = divisors().reduce((s, d) => s + d * (use[d] ?? 0), 0);
      set.replaceChildren(
        ...divisors().map((d) => {
          const r = el(`<div class="set"><span>Lots of ${d}</span></div>`);
          const less = el(`<button type="button" aria-label="One lot of ${d} less">−</button>`), more = el(`<button type="button" aria-label="One lot of ${d} more">+</button>`);
          less.disabled = !use[d];
          more.disabled = used + d > size;
          less.addEventListener("click", () => (use[d]--, draw()));
          more.addEventListener("click", () => ((use[d] = (use[d] ?? 0) + 1), draw()));
          r.append(less, el(`<b>${use[d] ?? 0}</b>`), more);
          return r;
        }),
      );
      const html = [];
      for (const d of divisors().reverse()) for (let i = 0; i < (use[d] ?? 0); i++) html.push(`<div class="pack">${"<i></i>".repeat(d)}</div>`);
      for (let i = used; i < size; i++) html.push('<div class="pack pack--one"><i></i></div>');
      field.innerHTML = html.join("");
      says.textContent = size - used ? `${size - used} ${size - used === 1 ? "point stays" : "points stay"} where ${size - used === 1 ? "it is" : "they are"}.` : "No point has to stay.";
    };
    const pick = choice(cases.map((c) => [c, `${c[0]} on ${c[1]}`]), cases[0], (c) => (([order, size] = c), (use = {}), draw()));
    box.append(el("<figcaption>A group with so many elements acts on so many points. Put as many points as you can into lots of more than one.</figcaption>"), pick, set, field, says);
    draw();
  },

  bench(box) {
    let step = X.steps.half, walk = [step.from];
    const svg = picture(box, "0 0 500 500", "The curve of the step, the diagonal and the walk");
    const side = el("<div></div>"), list = el('<ol class="digits"></ol>'), from = el('<label class="slider"><span>Begin at</span><input type="range" step="0.01"></label>');
    const input = from.querySelector("input");
    const draw = () => {
      const [a, b] = step.box, sx = (x) => ((x - a) / (b - a)) * 500, sy = (y) => 500 - sx(y);
      const cut = (v) => Math.max(-4000, Math.min(4000, v));
      svg.replaceChildren();
      S("line", { x1: 0, y1: 500, x2: 500, y2: 0, class: "diag" }, svg);
      if (a < 0) S("line", { x1: sx(0), y1: 0, x2: sx(0), y2: 500, class: "axis" }, svg), S("line", { x1: 0, y1: sy(0), x2: 500, y2: sy(0), class: "axis" }, svg);
      let d = "", pen = false;
      for (let i = 0; i <= 250; i++) {
        const x = a + ((b - a) * i) / 250, y = step.f(x);
        if (!Number.isFinite(y) || Math.abs(sy(y)) > 4000) pen = false;
        else (d += `${pen ? "L" : "M"}${sx(x).toFixed(1)} ${sy(y).toFixed(1)}`), (pen = true);
      }
      S("path", { d, class: "curve" }, svg);
      const pts = [];
      walk.forEach((x, i) => {
        if (!i) return pts.push([sx(x), sy(0 > a ? 0 : a)]);
        pts.push([sx(walk[i - 1]), sy(x)], [sx(x), sy(x)]);
      });
      S("polyline", { points: pts.map((p) => p.map(cut).join()).join(" "), class: "walk" }, svg);
      const last = pts[pts.length - 1];
      S("circle", { cx: cut(last[0]), cy: cut(last[1]), r: 7, class: "now" }, svg);
      const show = Math.max(0, walk.length - 9);
      list.start = show;
      list.replaceChildren(...walk.slice(show).map((x, i) => el(`<li value="${show + i}">${num(x)}</li>`)));
    };
    const go = (n) => {
      for (let i = 0; i < n; i++) {
        const x = step.f(walk[walk.length - 1]);
        if (!(Math.abs(x) < 1e12)) break;
        walk.push(x);
      }
      draw();
    };
    const load = (k) => {
      step = X.steps[k];
      const [a, b] = step.box, pos = k === "mean" || k === "away";
      input.min = k === "away" ? 1 : pos ? 0.1 : a;
      input.max = b;
      input.value = step.from;
      walk = [step.from];
      draw();
    };
    input.addEventListener("input", () => ((walk = [+input.value]), draw()));
    side.append(choice(Object.entries(X.steps).map(([k, s]) => [k, s.name]), "half", load), from, buttons([["Press", () => go(1)], ["Press ten times", () => go(10)], ["Begin again", () => ((walk = [+input.value]), draw())]]), list);
    box.append(side);
    load("half");
  },

  orbit(box) {
    let who = "Mars", M = 1, walk = [M];
    const svg = picture(box, "-2.15 -1.15 3.3 2.3", "The path of the planet or comet round the sun");
    const side = el("<div></div>"), list = el('<ol class="digits"></ol>');
    const draw = () => {
      const e = X.orbits[who], b = Math.sqrt(1 - e * e), at = (E) => [Math.cos(E) - e, -b * Math.sin(E)];
      svg.replaceChildren();
      S("ellipse", { cx: -e, cy: 0, rx: 1, ry: b, class: "orbit" }, svg);
      S("circle", { cx: 0, cy: 0, r: 0.045, class: "sun" }, svg);
      const [x, y] = at(X.kepler(M, e)), [u, v] = at(walk[walk.length - 1]);
      S("circle", { cx: x, cy: y, r: 0.04, class: "true" }, svg);
      S("circle", { cx: u, cy: v, r: 0.065, class: "guess" }, svg);
      const show = Math.max(0, walk.length - 8);
      list.replaceChildren(...walk.slice(show).map((E, i) => el(`<li value="${show + i}">${num(E)}</li>`)));
    };
    const go = (n) => {
      for (let i = 0; i < n; i++) walk.push(M + X.orbits[who] * Math.sin(walk[walk.length - 1]));
      draw();
    };
    side.append(
      choice([["Mars", "Mars"], ["Halley", "Halley’s comet"]], who, (w) => ((who = w), (walk = [M]), draw())),
      slider("The time $M$", 0, 6.28, 0.01, M, (v) => ((M = v), (walk = [M]), draw())),
      buttons([["Again", () => go(1)], ["Ten times", () => go(10)], ["Begin again", () => ((walk = [M]), draw())]]),
      list,
    );
    box.append(side, el("<figcaption>The yellow disc is the sun, not to scale. The small full point is where the body is, the ring is the present guess. Below the buttons stand the guesses for the angle.</figcaption>"));
    draw();
  },

  damp(box) {
    let m = 6;
    const svg = picture(box, "0 0 600 300", "How many presses are needed for each m");
    const says = line();
    const sx = (v) => 40 + ((v - 0.8) / 7.2) * 540, sy = (n) => 270 - n * 3.2;
    const draw = () => {
      svg.replaceChildren();
      S("line", { x1: 40, y1: 270, x2: 580, y2: 270, class: "axis" }, svg);
      for (const n of [25, 50, 75]) S("line", { x1: 40, y1: sy(n), x2: 580, y2: sy(n), class: "axis" }, svg), (S("text", { x: 32, y: sy(n) + 6, class: "small", "text-anchor": "end" }, svg).textContent = n);
      for (const v of [1, 2, 3, 4, 5, 6, 7, 8]) S("text", { x: sx(v), y: 294, class: "small", "text-anchor": "middle" }, svg).textContent = v;
      for (const v of tried) {
        const n = X.presses(v);
        if (n != null && n <= 82) S("circle", { cx: sx(v), cy: sy(n), r: v === m ? 7 : 4, class: v === m ? "now" : "was" }, svg);
      }
      const n = X.presses(m);
      if (n == null || n > 82) S("line", { x1: sx(m), y1: 10, x2: sx(m), y2: 270, class: "walk" }, svg);
      says.innerHTML = inline(`For $m = ${m.toFixed(2)}$: ${n == null ? "the walk does not settle on the solution within 400 presses." : `${n} presses for ten digits.`}`);
    };
    const tried = new Set([m]);
    box.append(el(`<figcaption>${inline("The step $x - \\frac{x^3+x-1}m$, from $x = 1$. Across: $m$. Up: the presses needed.")}</figcaption>`), slider("$m$", 0.8, 8, 0.05, m, (v) => ((m = v), tried.add(v), draw())), says);
    draw();
  },

  logistic(box) {
    let r = 2.8, all = false;
    const svg = picture(box, "0 0 640 300", "The first eighty places of the walk");
    const says = line();
    const cv = el('<canvas width="1280" height="600" hidden aria-label="The places visited in the long run, for each r"></canvas>');
    const settle = () => {
      let x = 0.2;
      for (let i = 0; i < 3000; i++) x = r * x * (1 - x);
      const seen = [x];
      for (let i = 0; i < 64; i++) {
        x = r * x * (1 - x);
        if (Math.abs(x - seen[0]) < 1e-5) return seen.length;
        seen.push(x);
      }
      return 0;
    };
    const draw = () => {
      svg.replaceChildren();
      let x = 0.2;
      const pts = [];
      for (let i = 0; i < 80; i++) pts.push([10 + i * 7.8, 290 - 280 * x]), (x = r * x * (1 - x));
      S("polyline", { points: pts.map((p) => p.join()).join(" "), class: "thin" }, svg);
      for (const [a, b] of pts) S("circle", { cx: a, cy: b, r: 3.4, class: "now" }, svg);
      const n = settle();
      says.innerHTML = inline(`$r = ${r.toFixed(3)}$. ${n === 1 ? "The walk settles on one place." : n ? `In the end the walk goes through ${n} places in turn.` : "No loop of up to 64 places."}`);
      if (all) chart();
    };
    const chart = () => {
      const c = cv.getContext("2d");
      c.clearRect(0, 0, 1280, 600);
      c.fillStyle = "#0f1720";
      for (let i = 0; i < 1280; i++) {
        const q = 2.6 + (1.4 * i) / 1280;
        let x = 0.3;
        for (let k = 0; k < 400; k++) x = q * x * (1 - x);
        c.globalAlpha = 0.35;
        for (let k = 0; k < 160; k++) (x = q * x * (1 - x)), c.fillRect(i, 590 - 580 * x, 1, 1.5);
      }
      c.globalAlpha = 1;
      c.fillStyle = "#c8321c";
      if (r >= 2.6) c.fillRect(((r - 2.6) / 1.4) * 1280 - 1.5, 0, 3, 600);
    };
    const row = buttons([["Show all r from 2.6 to 4 at once", () => ((all = !all), (cv.hidden = !all), row.firstChild.setAttribute("aria-pressed", all), draw())]]);
    box.append(el(`<figcaption>${inline("The first eighty places of the walk with $r\\,x(1-x)$, from $x = 0.2$.")}</figcaption>`), slider("$r$", 1, 4, 0.005, r, (v) => ((r = v), draw())), says, row, cv);
    draw();
  },

  future(box) {
    const N = 300, b = 4, h = b / N;
    const laws = {
      grow: ["$y'=y$", (t, y) => y, 1, [-2, 14]],
      cool: ["$y'=t-y$", (t, y) => t - y, 1, [-2, 6]],
      sway: ["$y'=\\sin(3t)\\,y$", (t, y) => Math.sin(3 * t) * y, 1, [-1, 4]],
      bend: ["$y'=2\\cos(y+t)$", (t, y) => 2 * Math.cos(y + t), 0, [-4, 4]],
    };
    const starts = { lazy: ["Nothing changes", (a) => () => a], wild: ["An absurd one", () => (t) => 2 + 2 * Math.sin(5 * t)] };
    let law = "grow", start = "lazy", walk;
    const svg = picture(box, "0 0 640 400", "The guesses for the future");
    const says = line();
    const go = (n) => {
      for (let i = 0; i < n; i++) walk.push(X.integrate(laws[law][1], laws[law][2], walk[walk.length - 1], h));
      draw();
    };
    const reset = () => {
      walk = [Array.from({ length: N + 1 }, (_, i) => starts[start][1](laws[law][2])(i * h))];
      draw();
    };
    const draw = () => {
      const [lo, hi] = laws[law][3], sy = (y) => Math.max(-300, Math.min(700, 400 - ((y - lo) / (hi - lo)) * 400));
      svg.replaceChildren();
      S("line", { x1: 0, y1: sy(0), x2: 640, y2: sy(0), class: "axis" }, svg);
      walk.slice(-6).forEach((y, i, l) => S("polyline", { points: y.map((v, j) => `${((j / N) * 640).toFixed(1)},${sy(v).toFixed(1)}`).join(" "), class: "guess-line", style: `opacity:${i === l.length - 1 ? 1 : 0.1 + 0.08 * i};stroke-width:${i === l.length - 1 ? 4 : 2}` }, svg));
      const n = walk.length - 1;
      says.textContent = n ? `After ${n} ${n === 1 ? "step" : "steps"}. The last two guesses differ by at most ${Math.max(...walk[n].map((v, i) => Math.abs(v - walk[n - 1][i]))).toPrecision(3)}.` : "The first guess.";
    };
    box.append(
      el(`<figcaption>${inline("The time runs from $0$ to $4$. The dark curve is the present guess, the pale ones are those before it.")}</figcaption>`),
      choice(Object.entries(laws).map(([k, v]) => [k, v[0]]), law, (k) => ((law = k), reset())),
      choice(Object.entries(starts).map(([k, v]) => [k, v[0]]), start, (k) => ((start = k), reset())),
      buttons([["Again", () => go(1)], ["Ten times", () => go(10)], ["Begin again", reset]]),
      says,
    );
    reset();
  },

  copier(box) {
    const N = 512;
    let maps = X.machines["Three halves"], ink = new Uint8Array(N * N), n = 0, dust = 0, dusty = false;
    const cv = el(`<canvas width="${N}" height="${N}" tabindex="0" aria-label="A sheet to draw on"></canvas>`);
    const c = cv.getContext("2d"), img = c.createImageData(N, N);
    const says = line();
    const show = () => {
      for (let i = 0; i < N * N; i++) {
        const v = ink[i];
        img.data.set(v ? [15, 23, 32, 255] : [255, 255, 255, 255], 4 * i);
      }
      c.putImageData(img, 0, 0);
    };
    const tell = () => (says.textContent = n ? `${n} ${n === 1 ? "copy" : "copies"} later.` : "Your sheet. Draw on it.");
    const dot = (x, y, r = 5) => {
      for (let i = Math.max(0, x - r); i <= Math.min(N - 1, x + r); i++) for (let j = Math.max(0, y - r); j <= Math.min(N - 1, y + r); j++) if ((i - x) ** 2 + (j - y) ** 2 <= r * r) ink[j * N + i] = 1;
    };
    const cat = () => {
      const pts = [[120, 400], [110, 180], [180, 240], [330, 240], [400, 180], [390, 400], [260, 450], [120, 400]];
      for (let i = 1; i < pts.length; i++) for (let k = 0; k <= 200; k++) dot(Math.round(pts[i - 1][0] + ((pts[i][0] - pts[i - 1][0]) * k) / 200), Math.round(pts[i - 1][1] + ((pts[i][1] - pts[i - 1][1]) * k) / 200));
      dot(200, 310, 14);
      dot(310, 310, 14);
      dot(255, 365, 9);
    };
    const wipe = (f) => {
      dust++;
      ink = new Uint8Array(N * N);
      n = 0;
      dusty = false;
      f?.();
      show();
      tell();
    };
    const copy = () => {
      dust++;
      const next = new Uint8Array(N * N);
      for (let j = 0; j < N; j++)
        for (let i = 0; i < N; i++)
          if (ink[j * N + i])
            for (const m of maps) {
              const [x, y] = X.apply(m, [(i + 0.5) / N, 1 - (j + 0.5) / N]);
              const u = Math.floor(x * N), v = Math.floor((1 - y) * N);
              if (u >= 0 && u < N && v >= 0 && v < N) next[v * N + u] = 1;
            }
      ink = next;
      n++;
      show();
      tell();
    };
    const sprinkle = () => {
      wipe();
      const me = dust;
      dusty = true;
      let p = [Math.random(), Math.random()], count = 0;
      // larger copies are chosen more often, so that the dust is even
      const w = maps.map((m) => Math.max(0.01, Math.abs(m[0] * m[3] - m[1] * m[2]))), sum = w.reduce((a, b) => a + b);
      const go = () => {
        if (me !== dust || !cv.isConnected) return;
        for (let k = 0; k < 600; k++) {
          let u = Math.random() * sum, i = 0;
          while (i < w.length - 1 && (u -= w[i]) > 0) i++;
          p = X.apply(maps[i], p);
          const a = Math.floor(p[0] * N), b = Math.floor((1 - p[1]) * N);
          if (a >= 0 && a < N && b >= 0 && b < N) ink[b * N + a] = 1;
        }
        count += 600;
        show();
        says.textContent = `${count} moves of one point.`;
        if (count < 60000) requestAnimationFrame(go);
      };
      go();
    };
    let last = null;
    const spot = (e) => {
      const r = cv.getBoundingClientRect();
      return [Math.round(((e.clientX - r.left) / r.width) * N), Math.round(((e.clientY - r.top) / r.height) * N)];
    };
    cv.addEventListener("pointerdown", (e) => {
      if (n || dusty) wipe();
      cv.setPointerCapture(e.pointerId);
      last = spot(e);
      dot(...last);
      show();
    });
    cv.addEventListener("pointermove", (e) => {
      if (!last) return;
      const p = spot(e), k = Math.max(1, Math.ceil(Math.hypot(p[0] - last[0], p[1] - last[1]) / 3));
      for (let i = 1; i <= k; i++) dot(Math.round(last[0] + ((p[0] - last[0]) * i) / k), Math.round(last[1] + ((p[1] - last[1]) * i) / k));
      last = p;
      show();
    });
    for (const t of ["pointerup", "pointercancel"]) cv.addEventListener(t, () => (last = null));
    const side = el("<div></div>");
    side.append(
      buttons([["Copy", copy], ["Dust", sprinkle]]),
      says,
      buttons([["Empty sheet", () => wipe()], ["A cat", () => wipe(cat)], ["A dot", () => wipe(() => dot(256, 256, 7))], ["A black sheet", () => wipe(() => ink.fill(1))]]),
      el('<p class="quiet">Other machines, with other copies:</p>'),
      choice(Object.keys(X.machines).map((k) => [k, k]), "Three halves", (k) => ((maps = X.machines[k]), wipe(cat))),
    );
    box.append(cv, side);
    wipe(cat);
  },

  basins(box) {
    const N = 420, first = [0, 0, 2];
    let view = first;
    const cv = el(`<canvas width="${N}" height="${N}" tabindex="0" aria-label="Which start leads to which zero"></canvas>`), c = cv.getContext("2d");
    const says = line();
    const tone = [[28, 79, 214], [255, 176, 0], [200, 50, 28]];
    const draw = () => {
      const img = c.createImageData(N, N), [a, b, r] = view;
      for (let j = 0; j < N; j++)
        for (let i = 0; i < N; i++) {
          const [k, n] = X.basin(a + ((2 * i) / N - 1) * r, b - ((2 * j) / N - 1) * r), q = 0.35 + 0.65 * Math.exp(-n / 9);
          img.data.set(k < 0 ? [15, 23, 32, 255] : [...tone[k].map((v) => 255 - (255 - v) * q), 255], 4 * (j * N + i));
        }
      c.putImageData(img, 0, 0);
      says.textContent = r === 2 ? "The complex numbers from −2 to 2 in both directions." : `Enlarged ${Math.round(2 / r)} times.`;
    };
    const into = (x, y) => {
      const [a, b, r] = view;
      if (r > 1e-9) view = [a + (2 * x - 1) * r, b - (2 * y - 1) * r, r / 4];
      draw();
    };
    cv.addEventListener("click", (e) => {
      const q = cv.getBoundingClientRect();
      into((e.clientX - q.left) / q.width, (e.clientY - q.top) / q.height);
    });
    const side = el("<div></div>");
    side.append(says, buttons([["Enlarge the middle", () => into(0.5, 0.5)], ["Back to the whole", () => ((view = first), draw())]]), el('<p class="quiet">The paler a point, the longer its walk.</p>'));
    box.append(cv, side);
    draw();
  },
};
