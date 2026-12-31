// The country of one reader, for the page of their account: what they have done is gold, and below it stand their ways
// and what they wrote.
import { library } from "./resume.js";
import { makeJourney } from "./journey.js";
import { country, home, mountScene } from "./scene.js";
import { surface } from "./surface.js";
import { watchTitles } from "./tree.js";
import { hrefOf } from "../../components/study/Board";
import { all, isEmpty } from "../../lib/study/store";
import { wordsToHtml } from "../../lib/study/words";

const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
const n = (k, w) => `${k} ${w}${k === 1 ? "" : "s"}`;
const RIDGE = "M0 26L36 18L58 20L96 10L118 13L160 3L200 26Z";

/** Returns what takes the picture away, or nothing if this reader has not begun. */
export async function mountYours(host, signal) {
  const [[D, placement], papers] = await Promise.all([library(), all().catch(() => [])]);
  if (signal.aborted) return;
  const { S, R, has, goal } = makeJourney(D, placement);
  const done = R.flatMap((_, i) => (has(i) ? [i] : []));
  if (!done.length && !S.goals.length) return void host.shadowRoot?.replaceChildren();
  const per = new Map();
  for (const i of done) if (D.subjects[R[i].t]) per.set(R[i].t, (per.get(R[i].t) ?? 0) + 1);
  // First the ways that were chosen, then the subjects in which something is done.
  const ways = [...new Set([...S.goals, ...[...per].sort((a, b) => b[1] - a[1]).map(([t]) => "subject-" + D.subjects[t].id)])].filter(goal);
  const line = (g, k) => {
    const o = goal(g),
      d = o.order.filter(has).length;
    return `<li><a href="/way#${S.goals.length === 1 && S.goals[0] === g ? "journey" : "to-" + g}"><span>${o.h}${S.rest.includes(g) ? " <small>resting</small>" : ""}</span><small>${d} of ${o.order.length}</small><svg viewBox="0 0 200 26" preserveAspectRatio="none" aria-hidden="true"><path d="${RIDGE}" fill="var(--moss-soft)"/><clipPath id="way-${k}"><rect width="${(200 * d) / Math.max(1, o.order.length)}" height="26"/></clipPath><path clip-path="url(#way-${k})" d="${RIDGE}" fill="var(--read)"/></svg></a></li>`;
  };
  const words = papers
    .filter((p) => p.id.startsWith("answer:") && p.answer?.source.trim())
    .sort((a, b) => b.changed - a.changed)
    .slice(0, 3);
  const boards = papers
    .filter((p) => (p.id.startsWith("board:") || p.id.startsWith("page:")) && !isEmpty(p))
    .sort((a, b) => b.changed - a.changed)
    .slice(0, 4);
  const root = surface(host);
  root.innerHTML = `<section class="scene scene--yours"><div class="on"><h2>Your country</h2><p>${done.length ? `${n(done.length, "step")} behind you${per.size ? `, in ${n(per.size, "subject")}` : ""}. What lies behind you is gold.` : "What you have done turns gold."}</p></div>${country("Your country: the library with what lies behind you in gold. Up and down choose a name, Enter goes there, minus goes back.")}</section>
    <div class="own"><section><h3>Your ways</h3><ul class="own__ways">${ways.map(line).join("")}</ul></section>${
      words.length
        ? `<section><h3>In your words</h3><ul class="own__words">${words.map((p) => `<li><a href="${esc(p.ask?.page ?? "/atom/" + p.id.slice(7))}"><div>${wordsToHtml(p.answer.source)}</div><small>${esc(p.title)}</small></a></li>`).join("")}</ul></section>`
        : ""
    }${
      boards.length
        ? `<section><h3>Pages and whiteboards</h3><ul class="own__papers">${boards.map((p) => `<li><a href="${esc(hrefOf(p.id))}">${esc(p.title || "Whiteboard")}</a></li>`).join("")}</ul><p><a href="/desk">All of it, on your desk</a></p></section>`
        : ""
    }</div>`;
  const section = root.querySelector(".scene"),
    titles = watchTitles(root, signal);
  home();
  const G = mountScene(section, D, {
    before: [root.querySelector(".on")],
    pick: (g) => void (location.href = "/atom/" + D.entries[g.slice(6)][0]),
    way: (g) => goal(g) && `<a class="btn btn--go" href="/way#to-${g}">Get here</a>`,
    hover: (title, e) => (title ? titles.show(title, new DOMRect(e.clientX, e.clientY, 0, 0)) : titles.hide()),
  }, signal);
  const own = new Set(done.filter((i) => D.readings[i]));
  G.walked = null;
  G.show({ goals: own.size ? [{ want: own, ink: [221, 132, 32] }] : [], had: has });
  return () => G.destroy();
}
