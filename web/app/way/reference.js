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

/** Shared by the search sheet and /find. The index is computed only when
 * opened and has the same addresses as the original /way reference. */
export async function reference(host, route, signal, browse, toggle) {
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

  const list = (l) => (l.length < 2 ? l.join("") : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`);

  const plus = (i) => {
    const [id, title, kind] = D.entries[i];
    return `<button type="button" class="plus" data-plus="${i}" data-page="/atom/${id}" data-title="${esc(title)}" aria-label="Add ${esc(title)} to your journey">+</button>`;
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
          `<section><h3>${esc(p.h)}</h3><ul>${p.themes.map((x) => `<li><a href="${theme(x.f)}">${esc(x.text)}</a> <span>${x.n}</span></li>`).join("")}</ul>${p.chapters.length ? `<p class="quiet">Told from the beginning in ${list(p.chapters.map((q) => `<a href="/inquiry/${D.inquiries[q].id}">${D.inquiries[q].h}</a><button type="button" class="plus" data-page="/inquiry/${D.inquiries[q].id}" data-title="${esc(D.inquiries[q].name)}" aria-label="Add ${esc(D.inquiries[q].name)} to your journey">+</button>`))}</p>` : ""}</section>`,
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
    const link = (i, x) => `<a href="/atom/${E[i][0]}"${E[i][2] === "definition" ? ' class="def"' : ""}>${esc(x)}</a>${plus(i)}`;
    const row = (h) => {
      const main_ = h.themes.length
        ? `<a class="top" href="${theme(h.themes[0])}">${esc(h.text)}</a> <span>theme</span>`
        : h.own.length
          ? link(h.own[0], h.text)
          : `<b>${esc(h.text)}</b>`;
      const more = [
          ...h.themes
            .slice(1)
            .map(
              (f) =>
                `<a class="top" href="${theme(f)}">${esc(D.families[f][0])}</a> <span>theme in ${esc(D.subjects[D.families[f][1]]?.title ?? "Techniques")}</span>`,
            ),
          ...h.own.slice(h.themes.length ? 0 : 1).map((i) => `${link(i, h.text)} <span>${esc(E[i][3])}</span>`),
          ...h.under.map((i) => link(i, E[i][1])),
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
        ? `<h2 class="letter">${esc(D.subjects[t].title)}</h2>${fields(t)}<p><a class="btn" href="/way#subject-${id}">Study it from the beginning</a></p>`
        : `<div class="fields">${D.subjects
            .map((x, k) => [x, Ref.contents(D, k), k])
            .filter(([, c]) => c.length)
            .map(
              ([x, c]) =>
                `<section><h3><a href="#themes-${x.id}">${esc(x.title)}</a></h3><p>${c.map((p) => esc(p.h)).join(", ")}</p></section>`,
            )
            .join("")}<section><h3><a href="${theme(tech)}">Techniques</a></h3><p>What one can try, in any subject</p></section></div>`
    }</section>`;
  }
  function oneTheme(c) {
    const f = D.families.findIndex((x) => x[2] === c);
    if (f < 0) return themes("all");
    const [name, t] = D.families[f],
      l =
        t < 0
          ? D.entries.flatMap((e, i) => (e[7] === f ? [i] : [])).sort((a, b) => Ref.sort(D.entries[a][1], D.entries[b][1]))
          : Ref.theme(D, f),
      C = t < 0 ? [] : Ref.contents(D, t),
      seq = C.flatMap((p) => p.themes),
      k = seq.findIndex((x) => x.f === f),
      P = C.find((p) => p.themes.some((x) => x.f === f));
    main.innerHTML = `<article class="read"><p class="crumbs"><a href="#themes-all">Reference</a>${t < 0 ? "" : ` / <a href="#themes-${D.subjects[t].id}">${esc(D.subjects[t].title)}</a>${P ? ` / ${esc(P.h)}` : ""}`}</p><h1>${esc(name)}</h1><p class="quiet">${n(l.length, "entry").replace("entrys", "entries")}${t < 0 ? "" : ", each after those of this theme that it needs"}</p><ul class="entries">${l
      .map((i) => {
        const e = D.entries[i];
        return `<li><a href="/atom/${e[0]}"${e[2] === "definition" ? ' class="def"' : e[1].endsWith("…") ? ' class="faint"' : ""}>${esc(e[1])}</a>${plus(i)}${e[2] === "statement" ? "" : `<span>${KINDS[e[2]]}</span>`}</li>`;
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
    if (a && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey) {
      e.preventDefault();
      browse(a.hash.slice(1));
    }
    const b = e.target.closest("button");
    if (b?.dataset.jump) {
      const h = main.querySelector("#syl-" + b.dataset.jump);
      h?.scrollIntoView({ block: "start" });
      h?.focus({ preventScroll: true });
    }
    if (b?.dataset.page) toggle({ href: b.dataset.page, title: b.dataset.title,
      kind: b.dataset.plus ? KINDS[D.entries[b.dataset.plus][2]] : "Inquiry" });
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
