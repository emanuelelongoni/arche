import { inline, el, store } from "./kit.js";
import { parse, chapter } from "./page.js";
import { pieces } from "./pieces.js";
import left from "./one-left-over.js";
import again from "./again-and-again.js";

const pilots = { "one-left-over": parse(left), "again-and-again": parse(again) };
const main = document.querySelector("main");
const nav = document.querySelector("#chapters");

function home() {
  nav.replaceChildren();
  document.title = "Two inquiries at full length";
  const box = el('<div class="home"><h1>Two inquiries at full length</h1><p class="home__lead">An inquiry is one question, held until you can answer it. Each of these has seven chapters. You try first, and a proof follows. What you write stays in this browser.</p></div>');
  for (const [id, p] of Object.entries(pilots)) {
    const at = store.get(`pilot:${id}:at`, 0);
    box.append(
      el(`<section class="pilot pilot--${id}"><div><h2><a href="#${id}/1">${p.title}</a></h2><p class="pilot__q">${inline(p.question)}</p><p>${inline(p.sees)}</p>${at > 1 ? `<p><a href="#${id}/${at}">Go on with chapter ${at}</a></p>` : ""}</div>
      <ol>${p.chapters.map((c, i) => `<li><a href="#${id}/${i + 1}"><b>${inline(c.title)}</b><span>${inline(c.ask)}</span></a></li>`).join("")}</ol></section>`),
    );
  }
  box.append(el('<p class="home__note">Two drafts by Opus 5.6, 27 December 2026. No proof here has been certified in Lean, and nobody has reviewed them independently.</p>'));
  main.replaceChildren(box);
}

function show(id, n) {
  const p = pilots[id];
  const c = p.chapters[n - 1];
  store.set(`pilot:${id}:at`, n);
  document.title = `${c.title}, ${p.title}`;
  nav.replaceChildren(el(`<details><summary>${n} of ${p.chapters.length}: ${inline(c.title)}</summary><ol>${p.chapters.map((d, i) => `<li><a href="#${id}/${i + 1}"${i === n - 1 ? ' aria-current="page"' : ""}>${inline(d.title)}</a></li>`).join("")}</ol></details>`));
  const next = p.chapters[n];
  const box = el(`<article class="chapter pilot--${id}"><header><p class="chapter__in"><b>${p.title}</b> <span>${inline(p.question)}</span></p><h1>${inline(c.title)}</h1><p class="chapter__ask">${inline(c.ask)}</p>${n === 1 ? `<p class="chapter__sees">${inline(p.sees)}</p>` : ""}</header></article>`);
  main.replaceChildren(box);
  box.append(chapter(id, c.body, pieces));
  box.append(el(next ? `<footer><a class="next" href="#${id}/${n + 1}"><span>Next chapter</span><b>${inline(next.title)}</b> <i>${inline(next.ask)}</i></a></footer>` : '<footer><a class="next" href="#"><b>To the other inquiry</b></a></footer>'));
}

function route() {
  const [id, n] = location.hash.slice(1).split("/");
  if (pilots[id]) show(id, Math.min(pilots[id].chapters.length, Math.max(1, +n || 1)));
  else home();
  scrollTo(0, 0);
}
addEventListener("hashchange", route);
document.addEventListener("click", (e) => {
  const d = nav.querySelector("details");
  if (d && !d.contains(e.target)) d.open = false;
});
route();
