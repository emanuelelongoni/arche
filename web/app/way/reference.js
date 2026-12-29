import { Ref } from "./ref.js";
import { library } from "./resume.js";
import { surface } from "./surface.js";

export const KINDS = {
  representation: "Representation",
  statement: "Theorem",
  definition: "Definition",
  technique: "Technique",
  object: "Example",
  construction: "Construction",
};

/** Shared by the search sheets, /find and /library. The index is computed only when
 * opened and has the same addresses as the original /way reference. */
export async function reference(host, route, signal, browse, toggle, planning) {
  const [D] = await library();
  if (signal.aborted) return;
  const main = surface(host);
  main.classList.add("reference");
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");

  const flat = (s) =>
    s
      .normalize("NFD")
      .replace(/[\u0300-\u036f]/g, "")
      .replace(/[‘’]/g, "'")
      .toLowerCase();

  const n = (k, w) => `${k} ${w}${k === 1 ? "" : "s"}`;

  const add = (href, title, kind) =>
    `<button type="button" class="plus" data-page="${href}" data-kind="${kind}" data-title="${esc(title)}" aria-label="Add ${esc(title)} to your journey">+</button>`;
  const entry = (i, title) => {
    const [id, name, kind] = D.entries[i];
    const style = kind === "definition" ? "def" : name.endsWith("…") ? "faint" : "";
    return `<a href="${planning ? "#atom-" + id : "/atom/" + id}" class="${style}">${esc(title)}</a>${add("/atom/" + id, name, KINDS[kind])}`;
  };
  const inquiry = (q) => {
    const { id, h, name } = D.inquiries[q];
    return `<a href="${planning ? "#to-question-" + id : "/inquiry/" + id}">${h}</a>${add("/inquiry/" + id, name, "Inquiry")}`;
  };
  const course = (t, label) => {
    const { id, title } = D.subjects[t];
    const path = "#to-subject-" + id;
    return `<a href="${planning ? path : "/way" + path}">${label}</a>${add("/way" + path, title, "Subject")}`;
  };
  const theme = (f) => `#theme-${D.families[f][2]}`,
    sid = (t) => (t === null ? "all" : D.subjects[t].id);
  const LETTERS = [..."ABCDEFGHIJKLMNOPQRSTUVWXYZ"];
  /** The letters, for everything or for one subject. */
  const bar = (t, on) => {
    const there = new Set(Ref.of(D, t).map((h) => h.l));
    return `<nav class="az" aria-label="A to Z">${LETTERS.map((l) => (there.has(l) ? `<a href="#az-${sid(t)}-${l}"${l === on ? ' aria-current="page"' : ""}>${l}</a>` : `<span>${l}</span>`)).join("")}</nav>`;
  };
  const fields = (t) =>
    `<div class="fields">${Ref.contents(D, t)
      .map(
        (p) =>
          `<section><h3>${esc(p.h)}</h3><ul>${p.themes.map((x) => `<li><a href="${x.n ? theme(x.f) : "/family/" + D.families[x.f][2]}">${esc(x.text)}</a>${x.n ? ` <span>${x.n}</span>` : ""}</li>`).join("")}</ul>${p.chapters.length ? `<p class="quiet">Inquiries</p><ul class="related">${p.chapters.map((q) => `<li>${inquiry(q)}</li>`).join("")}</ul>` : ""}</section>`,
      )
      .join("")}</div>`;
  /** What stands at the head of each page of the reference: how it is ordered, and of what. */
  function shelf(how, t, l = "A") {
    const opts = [["all", "All subjects"], ...D.subjects.flatMap((x, k) => (D.themes.some((y) => y[0] === k) ? [[x.id, x.title]] : []))];
    return `<div class="shelf"><h1>Reference</h1><div class="shape"><a class="pill" href="#az-${sid(t)}-${l}"${how === "az" ? ' aria-current="page"' : ""}>A to Z</a><a class="pill" href="#themes-${sid(t)}"${how === "themes" ? ' aria-current="page"' : ""}>By theme</a><label><span class="sr">Subject</span><select data-shelf="${how}" data-letter="${l}">${opts.map(([id, x]) => `<option value="${id}"${id === sid(t) ? " selected" : ""}>${esc(x)}</option>`).join("")}</select></label></div></div>`;
  }
  const tOf = (id) => {
    const t = D.subjects.findIndex((x) => x.id === id);
    return t < 0 ? null : t;
  };
  function az(id) {
    const m = /^(.*)-([A-Z])$/.exec(id) ?? [0, id, "A"],
      t = tOf(m[1]),
      all = Ref.of(D, t),
      l = all.some((h) => h.l === m[2]) ? m[2] : all.find((h) => h.l !== "#")?.l,
      E = D.entries;
    const heads = all.filter((h) => h.l === l),
      two = (h) => {
        const x = flat(h.text).replace(/[^\p{L}\p{N}]/gu, "");
        return /^\p{L}{2}/u.test(x) ? x.slice(0, 2) : l.toLowerCase();
      },
      groups = [];
    heads.forEach((h) => {
      const k = two(h);
      let g = groups.find((x) => x.k === k);
      if (!g) groups.push((g = { k, l: [] }));
      g.l.push(h);
    });
    const row = (h) => {
      const main_ = h.themes.length
        ? `<a class="top" href="${theme(h.themes[0])}">${esc(h.text)}</a> <span>theme</span>`
        : h.own.length
          ? entry(h.own[0], h.text)
          : `<b>${esc(h.text)}</b>`;
      const more = [
          ...h.themes
            .slice(1)
            .map(
              (f) =>
                `<a class="top" href="${theme(f)}">${esc(D.families[f][0])}</a> <span>theme in ${esc(D.subjects[D.families[f][1]]?.title ?? "Techniques")}</span>`,
            ),
          ...h.own.slice(h.themes.length ? 0 : 1).map((i) => `${entry(i, h.text)} <span>${esc(E[i][3])}</span>`),
          ...h.under.map((i) => entry(i, E[i][1])),
        ],
        few = more.length <= 4;
      return `<li>${main_}${more.length ? (few ? `<ul>${more.map((x) => `<li>${x}</li>`).join("")}</ul>` : `<details><summary>${more.length} entries</summary><ul>${more.map((x) => `<li>${x}</li>`).join("")}</ul></details>`) : ""}</li>`;
    };
    const cap = (k) => k[0].toUpperCase() + k.slice(1),
      big = heads.length > 40,
      n0 = LETTERS.filter((x) => all.some((h) => h.l === x)),
      at = n0.indexOf(l);
    main.innerHTML = `<section>${shelf("az", t, l)}${bar(t, l)}${big ? `<nav class="az az--two" aria-label="Within ${l}">${groups.map((g) => `<button type="button" data-jump="${g.k}">${cap(g.k)}</button>`).join("")}</nav>` : ""}<h2 class="letter">${l}</h2>${big ? groups.map((g) => `<section class="syl"><h3 id="syl-${g.k}" tabindex="-1">${cap(g.k)}</h3><ul class="index">${g.l.map(row).join("")}</ul></section>`).join("") : `<ul class="index">${heads.map(row).join("")}</ul>`}<p class="turn">${at > 0 ? `<a class="btn" href="#az-${sid(t)}-${n0[at - 1]}">${n0[at - 1]}</a>` : ""} ${at < n0.length - 1 ? `<a class="btn" href="#az-${sid(t)}-${n0[at + 1]}">${n0[at + 1]}</a>` : ""}</p></section>`;
  }
  function themes(id) {
    const t = tOf(id),
      tech = D.families.findIndex((f) => f[1] < 0);
    main.innerHTML = `<section>${shelf("themes", t)}${
      t !== null
        ? `<h2 class="letter">${esc(D.subjects[t].title)}</h2>${D.courses[t].length ? `<p>${course(t, "See the journey")}</p>` : ""}${fields(t)}`
        : `<div class="fields">${D.subjects
            .map((x, k) => [x, Ref.contents(D, k), k])
            .filter(([, c]) => c.length)
            .map(
              ([x, c, t]) =>
                `<section><h3>${planning && D.courses[t].length ? course(t, esc(x.title)) : `<a href="#themes-${x.id}">${esc(x.title)}</a>`}</h3><p>${c.map((p) => esc(p.h)).join(", ")}</p></section>`,
            )
            .join("")}<section><h3><a href="${theme(tech)}">Techniques</a></h3><p>What one can try, in any subject</p></section></div>`
    }</section>`;
  }
  function oneTheme(c) {
    const f = D.families.findIndex((x) => x[2] === c);
    if (f < 0 || D.families[f][1] === null) return themes("all");
    const [name, t] = D.families[f],
      l =
        t < 0
          ? D.entries.flatMap((e, i) => (e[7] === f ? [i] : [])).sort((a, b) => Ref.sort(D.entries[a][1], D.entries[b][1]))
          : Ref.theme(D, f),
      C = t < 0 ? [] : Ref.contents(D, t),
      seq = C.flatMap((p) => p.themes),
      k = seq.findIndex((x) => x.f === f),
      P = C.find((p) => p.themes.some((x) => x.f === f));
    main.innerHTML = `<article class="read"><p class="crumbs"><a href="#themes-all">Reference</a>${t < 0 ? "" : ` / <a href="#themes-${D.subjects[t].id}">${esc(D.subjects[t].title)}</a>${P ? ` / ${esc(P.h)}` : ""}`}</p><h1>${esc(name)}</h1><p class="quiet">${l.length ? n(l.length, "entry").replace("entrys", "entries") + (t < 0 ? "" : ", each after those of this theme that it needs") : ""}${t < 0 ? "" : ` <a href="/family/${c}">All texts in this family</a>`}</p><ul class="entries">${l
      .map((i) => {
        const e = D.entries[i];
        return `<li>${entry(i, e[1])}${e[2] === "statement" ? "" : `<span>${KINDS[e[2]]}</span>`}</li>`;
      })
      .join(
        "",
      )}</ul>${k >= 0 ? `<p class="turn">${k ? `<a class="btn" href="${theme(seq[k - 1].f)}">${esc(seq[k - 1].text)}</a>` : ""} ${k < seq.length - 1 ? `<a class="btn" href="${theme(seq[k + 1].f)}">${esc(seq[k + 1].text)}</a>` : ""}</p>` : ""}</article>`;
  }

  const [type, ...parts] = route.split("-");
  const id = parts.join("-");
  if (type === "az") az(id);
  else if (type === "theme") oneTheme(id);
  else themes(type === "themes" ? id : "all");
  main.addEventListener("change", (e) => {
    const d = e.target.dataset;
    if (d.shelf) browse(d.shelf === "az" ? `az-${e.target.value}-${d.letter}` : `themes-${e.target.value}`);
  }, { signal });
  main.addEventListener("click", (e) => {
    const a = e.target.closest('a[href^="#"]');
    if (a && /^#(?:az|themes?)-/.test(a.hash) && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey) {
      e.preventDefault();
      browse(a.hash.slice(1));
    }
    const b = e.target.closest("button");
    if (b?.dataset.jump) {
      const h = main.querySelector("#syl-" + b.dataset.jump);
      h?.scrollIntoView({ block: "start" });
      h?.focus({ preventScroll: true });
    }
    if (b?.dataset.page) toggle({ href: b.dataset.page, title: b.dataset.title, kind: b.dataset.kind });
  }, { signal });
  return (included, added) => {
    for (const button of main.querySelectorAll("button[data-page]")) {
      const { page, title } = button.dataset;
      const done = included.has(page);
      button.textContent = done ? "✓" : "+";
      button.setAttribute("aria-label", done ? (added.has(page) ? "Remove " + title + " from your journey" : title + " is in your journey") : "Add " + title + " to your journey");
      button.disabled = done && !added.has(page);
    }
  };
}
