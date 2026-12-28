// The list of the inquiries, and one chapter at a time. all.js is written by the build from the texts.
import { inline, el, store } from "./kit.js";
import { chapter } from "./page.js";
import { parse } from "./parse.js";
import all from "./all.js";

const main = document.querySelector("main");
const nav = document.querySelector("#chapters");
const own = document.querySelector("#own");

function home() {
  nav.replaceChildren();
  document.title = "Inquiries";
  const box = el('<div class="home"><h1>Inquiries</h1></div>');
  for (const p of all) {
    const at = store.get(`pilot:${p.id}:at`, 0);
    box.append(
      el(`<section class="pilot" style="--you:${p.colour}"><div><h2><a href="#${p.id}/1">${p.title}</a></h2><p class="pilot__q">${inline(p.question)}</p>${at > 1 ? `<p><a href="#${p.id}/${at}">Go on with chapter ${at}</a></p>` : ""}</div>
      <ol>${p.chapters.map((c, i) => `<li><a href="#${p.id}/${i + 1}"><b>${inline(c.title)}</b><span>${inline(c.ask)}</span></a></li>`).join("")}</ol></section>`),
    );
  }
  box.append(el('<p class="home__note">Drafts. No proof has been compared with a certificate, and nobody has reviewed them independently. What you write stays in this browser.</p>'));
  main.replaceChildren(box);
}

/** The pieces and the style of an inquiry are fetched when it is opened. */
async function show(p, n) {
  const [{ default: text }, { pieces }] = await Promise.all([import(`./${p.id}/text.js`), import(`./${p.id}/pieces.js`)]);
  if (own.dataset.of !== p.id)
    await new Promise((done) => {
      own.dataset.of = p.id;
      own.onload = own.onerror = done;
      own.href = `${p.id}/style.css`;
    });
  const { chapters } = parse(text);
  const c = chapters[n - 1];
  store.set(`pilot:${p.id}:at`, n);
  document.title = `${c.title}, ${p.title}`;
  nav.replaceChildren(el(`<details><summary>${n} of ${chapters.length}: ${inline(c.title)}</summary><ol>${chapters.map((d, i) => `<li><a href="#${p.id}/${i + 1}"${i === n - 1 ? ' aria-current="page"' : ""}>${inline(d.title)}</a></li>`).join("")}</ol></details>`));
  const next = chapters[n];
  const box = el(`<article class="chapter" style="--you:${p.colour}"><header><p class="chapter__in"><b>${p.title}</b> <span>${inline(p.question)}</span></p><h1>${inline(c.title)}</h1><p class="chapter__ask">${inline(c.ask)}</p></header></article>`);
  main.replaceChildren(box);
  box.append(chapter(p.id, c.body, pieces));
  box.append(el(next ? `<footer><a class="next" href="#${p.id}/${n + 1}"><span>Next chapter</span><b>${inline(next.title)}</b> <i>${inline(next.ask)}</i></a></footer>` : '<footer><a class="next" href="#"><b>All inquiries</b></a></footer>'));
}

async function route() {
  const [id, n] = location.hash.slice(1).split("/");
  const p = all.find((q) => q.id === id);
  if (p) await show(p, Math.min(p.chapters.length, Math.max(1, +n || 1)));
  else home();
  scrollTo(0, 0);
}
addEventListener("hashchange", route);
document.addEventListener("click", (e) => {
  const d = nav.querySelector("details");
  if (d && !d.contains(e.target)) d.open = false;
});
route();
