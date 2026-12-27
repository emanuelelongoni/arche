// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group } from "../draw.js";
import * as X from "./math.js";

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
};
