// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, el, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const { range, has } = X;
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const list = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a.at(-1)}`);
/** Draw again, and give the focus back to the thing in the same place. */
const keep = (box, redraw) => {
  const all = () => [...box.querySelectorAll("button,[role=button],input")], at = all().indexOf(focused(box));
  redraw();
  if (at >= 0) all()[at]?.focus({ preventScroll: true });
};
const minus = (n) => String(n).replace("-", "−"), inside = (n) => (n < 0 ? `(${minus(n)})` : String(n));
const write = (g, x, y, text, cls = "") => (S("text", { x, y, dy: ".35em", "text-anchor": "middle", class: cls }, g).textContent = text);
const toggle = (cls, name, act, text = "") => { const b = el(`<button type="button" class="${cls}">${text}</button>`); b.setAttribute("aria-label", name); b.addEventListener("click", act); return b; };

export const pieces = {
  translate(box) {
    const says = line(), place = el('<div class="bw-two bw-guests"></div>'), t = [[1, 0, 1, 0], [0, 0, 1, 1], [0, 0, 0, 0]], H = ["a", "b", "c"];
    const show = () => {
      const table = el('<div class="bw-table"></div>'), row = (name, cells, act, cls = "") => {
        table.append(el(`<span class="bw-name ${cls}">${name}</span>`), ...cells.map((v, g) => act ? toggle(`bw-cell${v ? " bw-yes" : ""}`, `Guest ${g + 1}, ${name}: ${v ? "yes" : "no"}`, () => act(g), v ? "yes" : "no") : el(`<span class="bw-cell bw-still${v ? " bw-yes" : ""}${cls ? ` ${cls}` : ""}">${v ? "yes" : "no"}</span>`)));
      };
      table.append(el("<span></span>"), ...range(4).map((g) => el(`<b>${g + 1}</b>`)));
      H.forEach((h, i) => row(`Is it ${h}?`, t[i], (g) => ((t[i][g] = 1 - t[i][g]), keep(box, show))));
      const or = range(4).map((g) => t[1][g] | t[2][g]), not = t[0].map((v) => 1 - v), and = range(4).map((g) => t[0][g] & t[1][g]);
      const bad = String(or) === String(not) ? "" : "bw-bad", worse = and.some(Boolean) ? "bw-bad" : "";
      row("Is it b or c?", or, null, bad), row("Is it not a?", not, null, bad), row("Is it a and b?", and, null, worse);
      const svg = S("svg", { viewBox: "-120 -110 240 220", class: "bw-svg", role: "img", "aria-label": "Guests on the left, houses on the right, a line for each yes" }), y = (g) => -78 + 52 * g, z = (h) => -65 + 65 * h;
      t.forEach((r, h) => r.forEach((v, g) => v && S("line", { x1: -80, y1: y(g), x2: 76, y2: z(h), class: "bw-key" }, svg)));
      range(4).forEach((g) => (S("circle", { cx: -88, cy: y(g), r: 18, class: "bw-guest" }, svg), write(svg, -88, y(g), g + 1, "bw-light")));
      H.forEach((h, i) => (S("path", { d: `M66 ${z(i) + 20}v-24l22 -18l22 18v24z`, class: "bw-house" }, svg), write(svg, 88, z(i) + 5, h)));
      place.replaceChildren(table, svg);
      const yes = range(4).map((g) => H.filter((_, h) => t[h][g])), none = yes.findIndex((l) => !l.length), two = yes.findIndex((l) => l.length > 1);
      says.textContent = two >= 0 ? `Guest ${two + 1} says yes to ${list(yes[two])}. But no house is two houses at once.` : none >= 0 ? `Guest ${none + 1} says no to all three. But every house is a, b or c.` : "Everything fits. This translation comes from a map.";
    };
    box.append(says, place);
    show();
  },

  cuts(box) {
    const says = line(), place = el('<div class="bw-two"></div>');
    let key = "bent", s = 0, last = "";
    const show = () => {
      const P = X.plans[key], St = X.states(P.before), left = S("svg", { viewBox: "-125 -110 250 220", class: "bw-svg", role: "group", "aria-label": "The plan" });
      P.before.forEach((b, j) => b.forEach((i) => S("line", { x1: P.at[i][0], y1: P.at[i][1], x2: P.at[j][0], y2: P.at[j][1], class: "bw-line" }, left)));
      P.at.forEach(([x, y], j) => {
        const g = S("g", { class: `bw-job${has(s, j) ? " bw-done" : ""}`, transform: `translate(${x} ${y})` }, left);
        S("circle", { r: 20 }, g);
        write(g, 0, 0, "ABCD"[j]);
        press(g, `Job ${"ABCD"[j]}, ${has(s, j) ? "done" : "not done"}`, () => {
          const n = s ^ (1 << j);
          if (St.includes(n)) (s = n), (last = "");
          else last = has(s, j) ? `${"ABCD"[j]} cannot be undone, because something that was built on it is done.` : `${"ABCD"[j]} has to wait for ${list(P.before[j].filter((i) => !has(s, i)).map((i) => "ABCD"[i]))}.`;
          keep(box, show);
        });
      });
      const right = S("svg", { viewBox: "-125 -110 250 220", class: "bw-svg", role: "img", "aria-label": `All ${St.length} states` }), at = {};
      range(5).forEach((k) => { const L = St.filter((q) => X.size(q) === k); L.forEach((q, i) => (at[q] = [(i - (L.length - 1) / 2) * (L.length > 5 ? 42 : 50), 86 - 43 * k])); });
      X.covers(St).forEach(([a, b]) => S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: "bw-line" }, right));
      St.forEach((q) => S("circle", { cx: at[q][0], cy: at[q][1], r: q === s ? 11 : 7, class: q === s ? "bw-here" : "bw-state" }, right));
      place.replaceChildren(left, right);
      const done = range(4).filter((j) => has(s, j)).map((j) => "ABCD"[j]);
      says.textContent = last || (done.length === 0 ? "Nothing is done yet." : done.length === 4 ? "Everything is done." : `Done: ${list(done)}.`);
    };
    box.append(says, place, choice(Object.entries(X.plans).map(([k, p]) => [k, p.name]), key, (k) => ((key = k), (s = 0), (last = ""), show())));
    show();
  },

  maze(box) {
    const m = 4, n = 6, P = X.places(m, n), says = line(), place = el("<div></div>"), u = 60;
    const first = "00010000100100111000010001001100011110".split("").map(Number), start = () => P.map((_, i) => first[i % first.length] === 1);
    let w = start();
    const colours = ["#f3dcc9", "#cfe0ea", "#dfe6c4", "#e6d3e6", "#f4e6a8", "#cfe6df", "#ead0d0", "#d8d8ee", "#e3e3e3", "#f0d9f0"];
    const show = () => {
      const z = X.maze(m, n, w), names = [...new Set(range(m * n).map((r) => z.rooms.of[r]))], svg = S("svg", { viewBox: `-8 -8 ${n * u + 16} ${m * u + 16}`, class: "bw-svg", role: "group", "aria-label": "A maze with four rows of six rooms" });
      range(m * n).forEach((r) => S("rect", { x: (r % n) * u, y: Math.floor(r / n) * u, width: u + 0.5, height: u + 0.5, fill: colours[names.indexOf(z.rooms.of[r]) % colours.length] }, svg));
      const home = z.posts.of.out;
      P.forEach((p, i) => {
        const [a, b, c, d] = p.line.map((v) => v * u), joined = z.posts.of[p.posts[0]] === home;
        const g = S("g", { class: `bw-wall${w[i] ? (joined ? " bw-up" : " bw-up bw-loose") : ""}` }, svg), up = a === c;
        S("rect", { x: Math.min(a, c) - (up ? 13 : -13), y: Math.min(b, d) - (up ? -13 : 13), width: up ? 26 : u - 26, height: up ? u - 26 : 26, class: "bw-hit" }, g);
        S("line", { x1: a, y1: b, x2: c, y2: d }, g);
        press(g, `Between room ${p.rooms[0] + 1} and room ${p.rooms[1] + 1}: ${w[i] ? "wall" : "gap"}`, () => ((w[i] = !w[i]), keep(box, show)));
      });
      X.posts(m, n).slice(1).forEach((q) => { const [r, c] = q.split(",").map(Number); S("circle", { cx: c * u, cy: r * u, r: 5, class: `bw-post${z.posts.of[q] === home ? "" : " bw-loose"}` }, svg); });
      S("rect", { x: 0, y: 0, width: n * u, height: m * u, class: "bw-outer" }, svg);
      place.replaceChildren(svg);
      const r = z.rooms.count, q = z.posts.count - 1;
      says.textContent = r === 1 && !q ? "A good maze. All rooms are connected, and every post is joined to the outer wall." : `${r === 1 ? "All rooms are connected" : `The rooms fall into ${r} parts`}. ${q ? `Of the walls and posts ${many(q, "piece stands", "pieces stand")} alone.` : "Every post is joined to the outer wall."}`;
    };
    box.append(says, place, buttons([["As at the beginning", () => ((w = start()), show())], ["All walls", () => ((w = P.map(() => true)), show())], ["No walls", () => ((w = P.map(() => false)), show())]]));
    show();
  },

  bakery(box) {
    const says = line(), place = el('<div class="bw-counters"></div>'), order = [2, 1], price = [1, 1];
    const names = [["White loaves", "Dark loaves"], ["Wheat dough", "Rye dough"], ["Flour", "Water"]], heads = ["Loaves", "Dough", "Shopping"];
    const show = () => {
      const q = X.forward(order), p = X.backward(price);
      place.replaceChildren(...range(3).map((k) => el(`<div><h4>${heads[k]}</h4>${range(2).map((i) => `<div class="bw-good"><span>${names[k][i]}</span><b class="bw-much">${q[k][i]}</b><em class="bw-cost">at ${p[k][i]}</em></div>`).join("")}<p>${range(2).map((i) => `${q[k][i]} · ${p[k][i]}`).join(" + ")} = <b>${q[k][0] * p[k][0] + q[k][1] * p[k][1]}</b></p></div>`)));
      says.textContent = `One more white loaf would cost ${p[0][0]} more, one more dark loaf ${p[0][1]} more.`;
    };
    const set = (a, i) => (v) => ((a[i] = v), show());
    box.append(says, place, slider("White loaves", 0, 6, 1, 2, set(order, 0)), slider("Dark loaves", 0, 6, 1, 1, set(order, 1)), slider("Price of flour", 0, 5, 1, 1, set(price, 0)), slider("Price of water", 0, 5, 1, 1, set(price, 1)));
    show();
  },

  back(box) {
    const at = { x: [-235, -80], y: [-235, 0], z: [-235, 80], a: [-85, -60], b: [-85, 60], c: [65, 30], R: [215, -30] }, input = { x: 1, y: 2, z: 3 };
    const says = line(), place = el("<div></div>"), op = { "+": "+", "*": "·" };
    let k = 0;
    const go = () => ((k = k === 4 ? 0 : k + 1), show());
    const row = buttons([["One step back", go]]), button = row.querySelector("button");
    const show = () => {
      const v = X.values(input), p = X.prices(v, k), svg = S("svg", { viewBox: "-285 -122 560 250", class: "bw-svg", role: "img", "aria-label": "Four steps from x, y and z to R" }), back = [...X.steps].reverse();
      X.steps.forEach(([c, , a, b]) => [a, b].forEach((f) => S("line", { x1: at[f][0], y1: at[f][1], x2: at[c][0], y2: at[c][1], class: `bw-flow${k && back[k - 1][0] === c ? " bw-now" : back.slice(0, k).some((s) => s[0] === c) ? " bw-was" : ""}` }, svg)));
      const open = (n) => X.steps.slice(0, 4 - k).some(([, , a, b]) => a === n || b === n);
      for (const n in at) {
        const g = S("g", { transform: `translate(${at[n][0]} ${at[n][1]})`, class: "bw-node" }, svg), s = X.steps.find((r) => r[0] === n), known = n === "R" || back.slice(0, k).some(([, , a, b]) => a === n || b === n);
        S("rect", { x: -48, y: -29, width: 96, height: 58, rx: 6 }, g);
        write(g, 0, -13, `${n} = ${minus(v[n])}`, "bw-value");
        write(g, 0, 14, known ? `${open(n) && n !== "R" ? "so far " : "price "}${minus(p[n])}` : "", "bw-price");
        if (s) write(g, 0, -42, `${s[2]} ${op[s[1]]} ${s[3]}`, "bw-op");
      }
      place.replaceChildren(svg);
      if (!k) says.textContent = "R has the price 1. The other prices are empty.";
      else {
        const [c, o, a, b] = back[k - 1], q = p[c];
        says.textContent = (o === "+" ? `${c} = ${a} + ${b} has the price ${minus(q)}. Both ${a} and ${b} get ${minus(q)}.` : `${c} = ${a} · ${b} has the price ${minus(q)}. So ${a} gets ${minus(q)} · ${inside(v[b])} and ${b} gets ${minus(q)} · ${inside(v[a])}.`) + (k === 4 ? ` The slopes are ${minus(p.x)}, ${minus(p.y)} and ${minus(p.z)}.` : "");
      }
      button.textContent = k === 4 ? "Begin again" : "One step back";
    };
    box.append(says, place, row, ...["x", "y", "z"].map((n) => slider(`$${n}$`, -3, 5, 1, input[n], (v) => ((input[n] = v), show()))));
    show();
  },

  divisors(box) {
    const D = X.divisors(60), e = (d) => [d % 4 === 0 ? 2 : d % 2 === 0 ? 1 : 0, +(d % 3 === 0), +(d % 5 === 0)], says = line(), place = el('<div class="bw-plane"></div>');
    const spot = (d) => { const [a, b, c] = e(d); return [35 - a * 70 + c * 70, 128 - (a + b + c) * 64]; };
    let turned = false, chosen = [];
    const label = (d) => (turned ? 60 / d : d);
    const show = () => {
      const two = chosen.length === 2, low = two && X.gcd(...chosen), high = two && X.lcm(...chosen), svg = S("svg", { viewBox: "-160 -155 320 310", class: "bw-svg", role: "group", "aria-label": `The numbers that divide 60${turned ? ", turned round" : ""}` });
      const between = (x, a, b) => b % x === 0 && x % a === 0;
      for (const a of D) for (const b of D) if (b > a && b % a === 0 && [2, 3, 5].includes(b / a)) {
        const on = two && chosen.some((c) => (between(a, low, c) && between(b, low, c)) || (between(a, c, high) && between(b, c, high)));
        S("line", { x1: spot(a)[0], y1: spot(a)[1], x2: spot(b)[0], y2: spot(b)[1], class: `bw-line${on ? " bw-on" : ""}` }, svg);
      }
      for (const d of D) {
        const g = S("g", { class: `bw-div${chosen.includes(d) ? " bw-done" : ""}${two && (d === low || d === high) ? " bw-meet" : ""}`, transform: `translate(${spot(d)})` }, svg);
        S("circle", { r: 18 }, g);
        write(g, 0, 0, label(d));
        press(g, String(label(d)), () => ((chosen = chosen.includes(d) ? chosen.filter((c) => c !== d) : chosen.length === 2 ? [d] : [...chosen, d]), keep(box, show)));
      }
      place.replaceChildren(svg);
      if (!two) says.textContent = chosen.length ? `${label(chosen[0])}, and which other number?` : `${turned ? "Now each number stands below the numbers that divide it. " : ""}Press two numbers.`;
      else {
        const [a, b] = chosen.map(label);
        says.textContent = `Of ${a} and ${b} the greatest common divisor is ${X.gcd(a, b)}, ${turned ? "above" : "below"}, and the least common multiple is ${X.lcm(a, b)}, ${turned ? "below" : "above"}.`;
      }
    };
    box.append(says, place, buttons([["Turn round", () => ((turned = !turned), show())]]));
    show();
  },

  subgroups(box) {
    const G = { a: [4, 2], b: [3, 3], c: [6, 2], d: [4, 4] }, says = line(), place = el('<div class="bw-two"></div>'), table = el('<div class="bw-sizes"></div>');
    let key = "a", H = [0];
    const show = () => {
      const [m, n] = G[key], N = m * n, K = X.partner(m, n, H), all = X.subgroups(m, n);
      const grid = (title, set, act) => {
        const node = el(`<div><h4>${title}</h4><div class="bw-grid" style="--n:${m}"></div></div>`);
        for (const y of range(n).reverse()) for (const x of range(m)) { const g = x * n + y, on = set.includes(g), t = `${x}, ${y}`; node.lastChild.append(act ? toggle(`bw-dot${on ? " bw-in" : ""}`, `Place ${t}${on ? ", in the subgroup" : ""}`, () => act(g), t) : el(`<span class="bw-dot${on ? " bw-in" : ""}">${t}</span>`)); }
        return node;
      };
      place.replaceChildren(grid("Places", H, (g) => ((H = H.includes(g) ? [0] : X.span(m, n, [...H, g])), keep(box, show))), grid("Notes", K));
      table.replaceChildren(el("<span>Size</span>"), ...X.divisors(N).map((d) => el(`<b class="${d === H.length ? "bw-this" : ""}">${d}</b>`)), el("<span>Subgroups</span>"), ...X.divisors(N).map((d) => el(`<span>${all.filter((h) => h.length === d).length}</span>`)));
      table.style.setProperty("--k", X.divisors(N).length);
      says.textContent = `The subgroup has ${many(H.length, "place", "places")}. ${many(K.length, "note is", "notes are")} silent on all of it.`;
    };
    box.append(says, place, table, buttons([["Begin again", () => ((H = [0]), show())]]), choice(Object.entries(G).map(([k, [m, n]]) => [k, `$${m} \\cdot ${n}$ places`]), key, (k) => ((key = k), (H = [0]), show())));
    show();
  },
};
