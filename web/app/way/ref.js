// The library as a reference work: an index from A to Z as at the end of a good book, and a table of contents by theme.
// Both are computed from the names and the prerequisites of the entries. Nothing here touches the page.
const Ref = {};
{
  const flat = (s) =>
    s
      .normalize("NFD")
      .replace(/[\u0300-\u036f]/g, "")
      .replace(/[‘’]/g, "'")
      .toLowerCase();
  /** Of “Definition and proposition (the lower central series)” the name in it; without the article. */
  Ref.name = (t) => {
    const m =
      /^(?:definitions?|theorems?|propositions?|lemmas?|constructions?|corollar(?:y|ies)|examples?|remarks?|notation|facts?)\b[^(]*\((.+)\)\.?$/i.exec(
        t,
      );
    return (m ? m[1] : t).replace(/^(the|an?) (?=\S)/i, "").replace(/\.$/, "");
  };
  const up = (s) => s.replace(/^\p{Ll}(?![\p{L}]?-|\()/u, (c) => c.toUpperCase());
  const one = (w) =>
    /(ss|us|is|series)$/.test(w) || w.length < 4
      ? w
      : /ies$/.test(w)
        ? w.slice(0, -3) + "y"
        : /(ch|sh|x)es$/.test(w)
          ? w.slice(0, -2)
          : /(matr|vert|ind)ices$/.test(w)
            ? w.replace(/ices$/, (m) => (w.startsWith("matr") ? "ix" : "ex"))
            : /s$/.test(w)
              ? w.slice(0, -1)
              : w;
  const words = (s) =>
    flat(s)
      .split(/[^\p{L}\p{N}]+/u)
      .filter(Boolean)
      .map(one);
  const LIGHT = new Set(
    "the of a an and or in on by for with to from is are at as its it that what when how why which every each no not two one three if do does than between over under into only all any some can be has have more most must need there this these their them they same other finite general first second way case give form make use new set point number group space map function line sum"
      .split(" ")
      .map(one),
  );
  Ref.sort = (a, b) => a.localeCompare(b, "en", { sensitivity: "base", numeric: true, ignorePunctuation: true });
  Ref.letter = (s) => {
    const c = flat(s).replace(/[^\p{L}\p{N}]/gu, "")[0] ?? "#";
    return /[a-z]/.test(c) ? c.toUpperCase() : (/[a-z]/.exec(flat(s))?.[0] ?? "z").toUpperCase();
  };

  /** The index: heads, each with the entries filed under it. of: keeps to one subject. */
  Ref.index = (D) => {
    if (Ref.made) return Ref.made;
    const E = D.entries,
      named = E.flatMap((e, i) => (D.families[e[7]][1] === null || e[1].endsWith("…") || (/^[^\p{L}]/u.test(e[1]) && e[1].length > 40) ? [] : [i])),
      heads = new Map();
    const head = (key, text) => {
      let h = heads.get(key);
      if (!h) heads.set(key, (h = { key, text: up(text), own: [], under: [], themes: [] }));
      return h;
    };
    // People: a name before ’s, or a capital inside a title that is not the start of it.
    const people = new Map(),
      NO =
        /^(I|II|III|IV|V|The|A|An|Lean|Every|When|What|How|Why|Which|If|Two|Three|One|It|Its|Euclidean|Boolean|Abelian|English|Greek|Definition|Theorem|Proposition|Let|For|In|On)$/;
    for (const i of named) {
      const t = Ref.name(E[i][1]);
      for (const m of t.matchAll(/(?<=^|[\s–(-])(\p{Lu}\p{Ll}{2,}(?:[-–]\p{Lu}\p{Ll}{2,})*)(?=(['’]s?\b)|[\s,–).:?-]|$)/gu))
        if (!NO.test(m[1]) && (m[2] || m.index > 0))
          for (const p of m[1].split(/[–-]/)) if (p.length > 2) people.set(p, (people.get(p) ?? 0) + (m[2] || m[1] !== p ? 2 : 1));
    }
    const known = new Set([...people].filter(([, n]) => n > 1).map(([p]) => p));
    // The things that have a definition of their own, by a short name, and the themes.
    const vocabulary = new Map(),
      things = new Set(["definition", "object", "construction"]);
    for (const i of named)
      if (things.has(E[i][2])) {
        const t = Ref.name(E[i][1]),
          parts = t
            .split(/[,;]| and (?=\p{Ll}+( \p{Ll}+)?$)/u)
            .map((x) => x?.trim())
            .filter((x) => x && !/^\p{Ll}+( \p{Ll}+)?$/u.test(" "));
        for (const x of [t, ...(t.includes(",") ? parts : [])]) {
          const w = words(x);
          if (
            w.length &&
            w.length < 5 &&
            !w.every((v) => LIGHT.has(v)) &&
            !/\b(is|are|of a|of an|which|that|in which|ways?|same|its)\b/i.test(x)
          ) {
            const k = w.join(" ");
            if (!vocabulary.has(k)) vocabulary.set(k, x);
          }
        }
      }
    D.families.forEach(([t, subject], f) => {
      if (subject === null) return;
      const w = words(Ref.name(t));
      if (w.length < 4 && !w.every((v) => LIGHT.has(v))) {
        const k = w.join(" ");
        if (!vocabulary.has(k)) vocabulary.set(k, Ref.name(t));
      }
    });
    // Words that many titles share are heads too.
    const often = new Map();
    for (const i of named)
      for (const m of new Set(flat(Ref.name(E[i][1])).match(/[\p{L}]{5,}/gu) ?? [])) {
        const w = one(m);
        if (!LIGHT.has(w)) often.set(w, (often.get(w) ?? 0) + 1);
      }
    const first = new Map();
    vocabulary.forEach((x, k) => {
      const f = k.split(" ")[0];
      first.set(f, [...(first.get(f) ?? []), k]);
    });
    D.families.forEach(([t, subject], f) => {
      if (subject !== null) head(words(Ref.name(t)).join(" "), Ref.name(t)).themes.push(f);
    });
    for (const i of named) {
      const t = Ref.name(E[i][1]),
        w = words(t),
        k = w.join(" "),
        thing = things.has(E[i][2]) || E[i][2] === "technique";
      const at = new Set();
      let covered = new Set();
      for (let a = 0; a < w.length; a++) {
        const l = (first.get(w[a]) ?? [])
          .filter((x) => x === w.slice(a, a + x.split(" ").length).join(" "))
          .sort((x, y) => y.length - x.length)[0];
        if (l && !covered.has(a)) {
          at.add(l);
          l.split(" ").forEach((_, j) => covered.add(a + j));
        }
      }
      const who = [...new Set(t.split(/[^\p{L}]+/u))].filter((p) => known.has(p));
      if (thing || w.length < 4 || at.has(k)) head(k, t).own.push(i);
      else {
        let some = false;
        for (const x of at)
          if (x !== k) {
            head(x, vocabulary.get(x)).under.push(i);
            some = true;
          }
        if (!some && !who.length) head(k, t).own.push(i);
      }
      who.forEach((p) => {
        if (words(p).join(" ") !== k) {
          const h = head(`${flat(p)}, person`, p);
          h.person = true;
          h.under.push(i);
        }
      });
    }
    const all = [...heads.values()]
      .filter((h) => h.own.length + h.under.length + h.themes.length)
      .map((h) => ({ ...h, l: Ref.letter(h.text) }));
    all.forEach((h) => h.under.sort((a, b) => Ref.sort(Ref.name(E[a][1]), Ref.name(E[b][1]))));
    return (Ref.made = { heads: all.sort((a, b) => Ref.sort(a.text, b.text)), named: named.length, people: known });
  };
  /** What an index holds of one subject. */
  Ref.of = (D, t) => {
    const E = D.entries,
      mine = (i) => D.families[E[i][7]][1] === t;
    return t === null
      ? Ref.index(D).heads
      : Ref.index(D).heads.flatMap((h) => {
          const own = h.own.filter(mine),
            under = h.under.filter(mine),
            themes = h.themes.filter((f) => D.families[f][1] === t);
          return own.length + under.length + themes.length ? [{ ...h, own, under, themes }] : [];
        });
  };
  /** The contents of a subject: its fields, in each the themes of the catalogue and the chapters that tell of them. */
  Ref.contents = (D, t) => {
    const E = D.entries,
      size = (Ref.sizes ??= E.reduce((m, e) => m.set(e[7], (m.get(e[7]) ?? 0) + 1), new Map()));
    const parts = D.themes
        .filter((x) => x[0] === t)
        .map(([, h, l]) => ({
          h,
          themes: l.filter((f) => size.get(f)).map((f) => ({ f, text: D.families[f][0], n: size.get(f) })),
          chapters: [],
        })),
      filed = new Set(parts.flatMap((p) => p.themes.map((x) => x.f)));
    const rest = D.families.flatMap((x, f) => (x[1] === t && size.get(f) && !filed.has(f) ? [{ f, text: x[0], n: size.get(f) }] : []));
    // A chapter stands where most of what it tells is filed.
    const vote = D.inquiries.map(() => new Map());
    E.forEach((e) => {
      if (e[4]) {
        const m = vote[D.readings[e[5][0]].q],
          p = parts.findIndex((p) => p.themes.some((x) => x.f === e[7]));
        if (p >= 0) m.set(p, (m.get(p) ?? 0) + 1);
      }
    });
    D.inquiries.forEach((q, i) => {
      if (q.t === t && vote[i].size) parts[[...vote[i]].sort((a, b) => b[1] - a[1])[0][0]].chapters.push(i);
    });
    if (rest.length) parts.push({ h: "Further themes", themes: rest, chapters: [] });
    return parts.filter((p) => p.themes.length);
  };
  /** The entries of a theme, each after those it needs. */
  Ref.theme = (D, f) => {
    const E = D.entries,
      l = E.flatMap((e, i) => (e[7] === f ? [i] : [])),
      set = new Set(l),
      out = [],
      seen = new Set();
    const go = (i) => {
      if (seen.has(i)) return;
      seen.add(i);
      E[i][8].forEach((j) => set.has(j) && go(j));
      out.push(i);
    };
    [...l].sort((a, b) => Number(E[a][2] !== "definition") - Number(E[b][2] !== "definition") || a - b).forEach(go);
    return out;
  };
}

export { Ref };
