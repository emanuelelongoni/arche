import { Way } from "./way.js";
import { poset, width } from "./poset.js";

// The landscape previews, the planner and the reader's account use the same
// stages, layout, colours and progress. Only the space for the drawing differs.
export function treeTools({ R, topics, S, has }) {
  const left = (o) => o.order.filter((i) => !has(i));
  const next = (o) => o.id === "all" ? o.next : left(o)[0];
  const INKS = [
    [201, 118, 28],
    [44, 104, 156],
    [140, 66, 128],
    [186, 66, 48],
    [40, 130, 128],
    [96, 92, 176],
  ];
  const css = (c) => `rgb(${c.join(" ")})`;
  const ink = (g) => {
    if (S.inks[g] === undefined) {
      const used = S.goals.map((x) => S.inks[x]);
      S.inks[g] = [...INKS.keys()].find((k) => !used.includes(k)) ?? S.goals.length % INKS.length;
    }
    return INKS[S.inks[g]];
  };
  const dot = (g) => `<i class="dot" style="background:${css(ink(g))}"></i>`;
  const LEAF = (c = "") =>
    `<svg class="leaf ${c}" viewBox="-5 -8 10 16" aria-hidden="true"><path d="M0-7.4A8.5 8.5 0 0 1 0 7.4A8.5 8.5 0 0 1 0-7.4Z"/></svg>`;
  const leaves = (l, nx) =>
    `<span class="leaves" role="img" aria-label="${l.filter(has).length} of ${l.length} steps done">${l.map((i) => LEAF(has(i) ? "has" : i === nx ? "now" : "")).join("")}</span>`;
  const state = (s, nx) =>
    s.fruit && !s.read.length ? "" : s.read.every(has) ? "has" : s.read.includes(nx) ? "now" : s.read.some(has) ? "part" : "";

  // ── The picture ────────────────────────────────────────────────────────
  function tree(o, { small, chosen, room = 390, compact = false } = {}) {
    const nx = next(o),
      kinds = o.stages.map((s) => state(s, nx));
    if (!small) return cards(o, { nx, kinds, chosen, room, compact });
    // In a large poset the lines that pass by lie closer, or it would become wide and flat.
    const L = Way.layout(o.needs, { w: 16, h: 16, gap: 20, row: 38, thin: o.stages.length > 50 ? -14 : 12 });
    const held = o.stages.map((_, k) => {
      let c = 0;
      const seen = new Set();
      const go = (j) => o.needs.forEach((l, i) => l.includes(j) && !seen.has(i) && (seen.add(i), c++, go(i)));
      go(k);
      return c;
    });
    const line = L.lines
      .map(
        (e) =>
          `<path data-e="${e.from}-${e.to}" class="${kinds[e.from] === "has" ? "has" : ""}" style="stroke-width:${1.4 + Math.sqrt(held[e.from]) * 0.35}" d="${Way.curve(e.pts)}"/>`,
      )
      .join("");
    const p = 14;
    const buds = o.stages.map((s, k) => {
      const bud = s.fruit
        ? `<circle class="fruit" r="8"${s.for ? ` style="fill:${css(ink(s.for[0]))};stroke:none"` : ""}/>`
        : `<path class="leaf ${kinds[k]}" transform="scale(1.15)" d="M0-7.4A8.5 8.5 0 0 1 0 7.4A8.5 8.5 0 0 1 0-7.4Z"/>`;
      const title = nodeTitle(name(s));
      const control = compact ? `role="button" tabindex="${compact === "page" ? 0 : -1}" data-k="${k}" aria-label="${title}"` : "";
      return `<g transform="translate(${L.at[k]})" data-node-title="${title}" ${control}><circle r="15" fill="transparent"/>${bud}</g>`;
    });
    return `<svg class="mini" viewBox="${-p} ${-p} ${L.width + 2 * p} ${L.height + 2 * p}" role="${compact ? "group" : "img"}" aria-label="${o.stages.length} stages"><g class="lines">${line}</g>${buds.join("")}</svg>`;
  }
  /** The stages as cards. A leaf is a text, and it is golden once it has been read. */
  function cards(o, { nx, kinds, chosen, room, compact }) {
    const titles = o.stages.map((s) => nodeTitle(name(s)));
    const W = Math.max(compact ? 240 : 280, Math.floor(room));
    const M = poset(
      o.stages.map((s, k) => ({
        lines: lines(name(s), width(W) - 22),
        leaves: s.read.length,
        more: (s.kind ? 1 : 0) + (s.for && !s.fruit ? 1 : 0),
        done: kinds[k] === "has",
        now: kinds[k] === "now",
      })),
      o.needs,
      { width: W, compact },
    );
    const nodes = o.stages.map((s, k) => {
      const [x, y] = M.at[k];
      const marks = s.for && !s.fruit ? `<span class="dots2">${s.for.map(dot).join("")}</span>` : "";
      return `<button type="button" class="stage ${kinds[k]} ${s.fruit ? "goal" : ""}" data-k="${k}" data-node-title="${titles[k]}"
        ${kinds[k] === "now" ? 'aria-current="step"' : ""} aria-pressed="${k === chosen}"
        style="left:${(x - M.cell / 2).toFixed(1)}px;top:${(y - M.tall[k] / 2).toFixed(1)}px;width:${M.cell}px;height:${M.tall[k]}px${s.fruit && s.for ? `;--own:${css(ink(s.for[0]))}` : ""}">${s.kind ? `<small>${s.kind}</small>` : ""}<b>${name(s)}</b>${s.read.length ? leaves(s.read, nx) : ""}${marks}</button>`;
    });
    return `<div class="tree" style="width:${M.width}px;height:${M.height}px"><svg width="${M.width}" height="${M.height}" viewBox="0 0 ${M.width} ${M.height}" aria-hidden="true">${M.svg}</svg>${nodes.join("")}</div>`;
  }
  /** How many lines a name takes on a card. The names are measured, so that no card is too high or too low. */
  const pen = document.createElement("canvas").getContext("2d");
  pen.font = `italic 400 17px ${getComputedStyle(document.body).fontFamily}`;
  const lines = (html, wide) => {
    const box = document.createElement("span");
    box.innerHTML = html;
    box.querySelectorAll(".katex-mathml").forEach((el) => el.remove());
    let n = 1,
      x = 0;
    for (const word of box.textContent.trim().split(/\s+/)) {
      const w = pen.measureText(word).width * 1.02;
      if (x && x + 4 + w > wide) (n++, (x = w));
      else x += (x ? 4 : 0) + w;
      // A word that is too long is broken by the browser.
      if (x > wide) (n++, (x -= wide));
    }
    return Math.min(4, n);
  };
  const name = (s) => s.h + (s.part ? `, part ${s.part}` : "");

  /** All goals in one tree: each stage once, with the colours of the goals that it serves. */
  function united(p) {
    const live = p.lanes.filter((l) => !S.rest.includes(l.id));
    const L = live.length ? live : p.lanes,
      want = new Set(L.flatMap((l) => l.order)),
      aims = L.flatMap((l) => l.aims);
    const st = Way.stages(R, want, aims).map((s) => ({
        ...s,
        h: topics[s.q].h, kind: topics[s.q].kind,
        for: L.filter((l) => s.read.some((i) => l.want.has(i))).map((l) => l.id),
      })),
      part = {};
    st.forEach((s) => {
      const k = (part[s.q] = (part[s.q] ?? 0) + 1);
      if (k > 1) s.part = k;
    });
    const N = st.length;
    L.forEach((l) =>
      st.push({
        fruit: true,
        q: null,
        h: l.h,
        read: [],
        for: [l.id],
        on: st.slice(0, N).flatMap((s, k) => (s.read.some((i) => l.aims.includes(i)) ? [k] : [])),
      }),
    );
    return { id: "all", next: p.order[0], aims, want, stages: st, needs: Way.edges(R, st), order: st.flatMap((s) => s.read) };
  }

  return { left, next, css, ink, dot, LEAF, leaves, state, tree, name, united };
}

export function centreTree(pane) {
  const node = pane.querySelector('.stage[aria-pressed="true"]') ?? pane.querySelector(".stage.here") ?? pane.querySelector(".stage.now");
  if (!node) {
    pane.scrollLeft = (pane.scrollWidth - pane.clientWidth) / 2;
    return;
  }
  const box = node.getBoundingClientRect(), frame = pane.getBoundingClientRect();
  pane.scrollLeft += box.left + box.width / 2 - frame.left - pane.clientWidth / 2;
  pane.scrollTop += box.top + box.height / 2 - frame.top - pane.clientHeight / 2;
}

// Stage names may include typeset mathematics. Show its text once, without
// the parallel visual and screen-reader copies that KaTeX puts in the page.
export function nodeTitle(html) {
  const box = document.createElement("span");
  box.innerHTML = html;
  box.querySelectorAll(".katex-mathml").forEach((el) => el.remove());
  return box.textContent.trim().replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
}

/** Under the pointer or the keyboard, a stage shows everything that it rests on. */
export function watchWays(root, signal) {
  let on = null;
  const clear = () => {
    const tree = on?.closest(".tree, .mini");
    tree?.classList.remove("shown");
    tree?.querySelectorAll(".shows").forEach((el) => el.classList.remove("shows"));
    on = null;
  };
  const over = (e) => {
    const stage = e.target.closest?.(".tree .stage, .mini [data-k]");
    if (stage === on || (e.pointerType && e.pointerType !== "mouse") || (e.type === "focusin" && !stage?.matches(":focus-visible"))) return;
    clear();
    const tree = stage?.closest(".tree, .mini");
    if (!tree || tree.classList.contains("chosen")) return;
    on = stage;
    const ways = [...tree.querySelectorAll("[data-e]")].map((el) => [el, ...el.dataset.e.split("-")]),
      seen = new Set();
    const down = (k) => {
      if (seen.has(k)) return;
      seen.add(k);
      for (const [el, from, to] of ways) if (to === k) (el.classList.add("shows"), el.parentNode.append(el), down(from));
    };
    down(stage.dataset.k);
    if (seen.size > 1) tree.classList.add("shown");
  };
  root.addEventListener("pointerover", over, { signal });
  root.addEventListener("pointerleave", clear, { signal });
  root.addEventListener("focusin", over, { signal });
  root.addEventListener("focusout", clear, { signal });
}

/** The label must sit outside the scrolling tree, including on the very top row. */
export function watchTitles(root, signal) {
  const tip = document.createElement("div");
  tip.className = "journey-tip";
  tip.setAttribute("role", "tooltip");
  const hide = () => tip.remove();
  const show = (title, box) => {
    if (!title) return hide();
    tip.textContent = title;
    document.body.append(tip);
    const x = box.left + (box.width - tip.offsetWidth) / 2;
    const y = box.top - tip.offsetHeight - 9;
    tip.style.left = Math.max(8, Math.min(x, innerWidth - tip.offsetWidth - 8)) + "px";
    tip.style.top = (y >= 8 ? y : box.bottom + 9) + "px";
  };
  const over = (e) => {
    const node = e.target.closest?.("[data-node-title]");
    if (!node || node.contains(e.relatedTarget) || (e.pointerType && e.pointerType !== "mouse")) return;
    if (e.type === "focusin" && !node.matches(":focus-visible")) return;
    show(node.dataset.nodeTitle, node.getBoundingClientRect());
  };
  const out = (e) => {
    if (!e.target.closest?.("[data-node-title]")?.contains(e.relatedTarget)) hide();
  };
  root.addEventListener("pointerover", over, { signal });
  root.addEventListener("pointerout", out, { signal });
  root.addEventListener("focusin", over, { signal });
  root.addEventListener("focusout", hide, { signal });
  root.addEventListener("pointerdown", hide, { signal });
  root.addEventListener("scroll", hide, { signal, capture: true });
  window.addEventListener("scroll", hide, { signal });
  window.addEventListener("resize", hide, { signal });
  window.addEventListener("keydown", (e) => { if (e.key === "Escape") hide(); }, { signal });
  signal.addEventListener("abort", hide, { once: true });
  return { hide, show };
}
