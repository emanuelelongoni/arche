import { surface } from "./surface.js";
import { centreTree, hideWay, showWay, treeTools, watchTitles, watchWays } from "./tree.js";

/** A window on the current journey, without replacing the open text. */
export function mountPanel(host, D, journey, signal) {
  const { S, R, has, goal, plan } = journey;
  const { tree, united, name, next, LEAF, rests } = treeTools(journey);
  const o = S.goals.length > 1 ? united(plan()) : goal(S.goals[0]);
  const root = surface(host);
  root.classList.add("pocket");
  root.innerHTML = `<div class="tree-pane"></div>
    <div class="pocket-tools"><span>Choose a stage</span><button type="button" class="link">Whole tree</button></div>
    <div class="pocket-stage" hidden></div>`;
  const [pane, tools, details] = root.children;
  const toggle = tools.querySelector("button");
  const titles = watchTitles(root, signal);
  watchWays(root, signal);
  const here = location.pathname;
  const href = (i) => R[i].href;
  const isHere = (i) => href(i) === here || href(i) === here + location.hash;

  pane.innerHTML = tree(o, { room: pane.clientWidth, compact: true });
  const nodes = [...pane.querySelectorAll(".stage")];
  const current = o.stages.findIndex((s) => s.read.some(isHere));
  if (current >= 0) nodes[current].classList.add("here");
  const first = nodes[current] ?? pane.querySelector(".stage.now") ?? nodes.at(-1);
  const diagram = pane.firstElementChild;
  const tabStop = (node) => {
    for (const b of pane.querySelectorAll("[data-k]")) b.tabIndex = b === node ? 0 : -1;
  };
  tabStop(first);
  const position = () => {
    if (diagram.hidden) return;
    if (details.hidden) tools.hidden = diagram.offsetWidth <= pane.clientWidth && diagram.offsetHeight + 64 < pane.clientHeight;
    // On small phones the open text can be low in the list. Keep it
    // within reach through rotation without scrolling the page underneath.
    const current = details.querySelector('a[aria-current="page"]');
    if (current && !details.matches(":focus-within")) {
      const bottom = current.getBoundingClientRect().bottom - details.getBoundingClientRect().bottom;
      details.scrollTop = Math.max(0, Math.ceil(details.scrollTop + bottom));
    }
    centreTree(pane);
  };
  const resize = new ResizeObserver(position);
  resize.observe(pane);
  resize.observe(details);
  signal.addEventListener("abort", () => resize.disconnect(), { once: true });

  // A long journey can branch far beyond the panel. Keep its overview
  // available and let any bud take the reader back to the named stage.
  function overview(show) {
    titles.hide();
    diagram.hidden = show;
    toggle.textContent = show ? "My place" : "Whole tree";
    if (show) {
      pane.insertAdjacentHTML("beforeend", tree(o, { small: true, compact: true }));
      tabStop(pane.querySelector(`.mini [data-k="${first.dataset.k}"]`));
    } else {
      pane.querySelector(".mini")?.remove();
      tabStop(first);
      position();
    }
  }

  let chosen = null;
  function select(button) {
    titles.hide();
    if (diagram.hidden) overview(false);
    chosen?.setAttribute("aria-pressed", "false");
    const clearing = chosen === button;
    chosen = clearing ? null : button;
    if (clearing) hideWay(diagram);
    else showWay(diagram, button.dataset.k, "chosen");
    tabStop(button);
    if (clearing) {
      details.hidden = true;
      details.replaceChildren();
      button.focus({ preventScroll: true });
      return;
    }
    button.setAttribute("aria-pressed", "true");
    const s = o.stages[+button.dataset.k], nx = next(o);
    const links = s.read.map((i) => {
      const current = isHere(i) ? ' aria-current="page"' : "";
      const status = has(i) ? "Completed" : i === nx ? "Next" : "";
      return `<a href="${href(i)}"${current}>${LEAF(has(i) ? "has" : i === nx ? "now" : "")}<span>${R[i].kind !== "reading" ? `<small>${R[i].kind}</small>` : ""}${R[i].h}</span>
        ${status && `<small>${status}</small>`}</a>`;
    });
    const target = s.for ? goal(s.for[0]) : o;
    const topic = s.read.length ? "" : target.entry !== undefined
      ? `<a href="/atom/${D.entries[target.entry][0]}">Open the entry</a>`
      : `<a href="/way#to-${target.id}">See this journey</a>`;
    details.innerHTML = `<div><h2>${name(s)}</h2><button type="button" class="link" aria-label="Close stage">×</button></div>${topic}${links.join("")}${rests(o, +button.dataset.k)}`;
    details.hidden = false;
    details.scrollTop = 0;
    if (button.matches(":focus-visible")) details.querySelector("button").focus({ preventScroll: true });
    position();
  }
  root.addEventListener("click", (e) => {
    if (e.target.closest("button") === toggle) return overview(!diagram.hidden);
    const button = e.target.closest("[data-k]");
    if (button) select(nodes[+button.dataset.k]);
    else if (e.target.closest(".pocket-stage button")) select(chosen);
  }, { signal });
  root.addEventListener("keydown", (e) => {
    if (e.key === "Escape" && (chosen || diagram.hidden)) {
      e.stopPropagation();
      if (chosen) select(chosen);
      else {
        overview(false);
        toggle.focus();
      }
      return;
    }
    const node = e.target.closest("[data-k]");
    if (!node) return;
    const i = +node.dataset.k;
    if (diagram.hidden && (e.key === "Enter" || e.key === " ")) {
      e.preventDefault();
      select(nodes[i]);
      details.querySelector("button").focus();
      return;
    }
    const j = { ArrowUp: i + 1, ArrowRight: i + 1, ArrowDown: i - 1, ArrowLeft: i - 1, Home: 0, End: nodes.length - 1 }[e.key];
    if (j === undefined) return;
    e.preventDefault();
    if (nodes[j]) {
      const to = diagram.hidden ? pane.querySelector(`.mini [data-k="${j}"]`) : nodes[j];
      tabStop(to);
      to.focus();
    }
  }, { signal });
  position();
}
