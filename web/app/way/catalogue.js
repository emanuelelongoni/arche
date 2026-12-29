// Build from the release tree. A planned reading with no page cannot be a step.
import { plan } from "../../lib/inquiries";
import { subjectNames } from "../../lib/treatises";
import { courses } from "../../lib/placed";
import { familyIds, home, incoming, loadAtom, ROOT } from "../../lib/repo";
import { familyTitle, subjectOf } from "../../lib/subjects";
import { plainTitle, plainText, inline } from "../../lib/render";
import fields from "./themes.json";
import { plant } from "./grove.js";
import { Land } from "./land.js";
import { worksOf } from "./works.js";

export function catalogue() {
  const subjects = [],
    chapters = [],
    readings = [],
    raw = [];
  const written = new Set(subjectNames());
  for (const tree of plan().trees) {
    const t = subjects.length,
      start = readings.length;
    for (const part of tree.treatises)
      for (const chapter of part.inquiries) {
        const q = chapters.length;
        for (const r of chapter.readings) {
          const id = chapter.id + "/" + r.id,
            d = r.exists;
          if (!d) continue;
          raw.push(r);
          readings.push({
            id,
            d,
            t,
            q,
            h: inline(r.question),
            p: plainText(r.question),
            s: +(r.role === "spine"),
            a: inline(r.able[0] ?? ""),
            m: Math.min(60, Math.max(10, 5 * r.atoms.length)),
            n: [],
            w: {},
          });
        }
        if (readings.at(-1)?.q === q) {
          const title = chapter.title || chapter.question;
          chapters.push({
            id: chapter.id,
            t,
            b: part.id,
            name: plainText(title),
            h: inline(title),
            q: inline(chapter.question),
            p: plainText(chapter.question),
          });
        }
      }
    subjects.push({ id: tree.id, title: tree.title, written: written.has(tree.id), n: readings.length - start });
  }
  const at = new Map(readings.map((r, i) => [r.id, i])),
    shown = new Map();
  for (const list of ["atoms", "shows"])
    raw.forEach((r, i) =>
      r[list].forEach((id) => {
        if (!shown.has(id)) shown.set(id, i);
      }),
    );
  raw.forEach((r, i) => {
    for (const [id, why] of Object.entries(r.needs)) {
      const j = at.get(id);
      if (j === undefined) {
        readings[i].missing = true;
        continue;
      }
      readings[i].n.push(j);
      if (why) readings[i].w[j] = inline(why);
    }
  });
  const ideas = courses(ROOT, readings).paths.map((x) => ({
    id: x.id,
    h: inline(x.title),
    q: inline(x.question),
    r: x.stations.flatMap((s) => s.read),
  }));
  const families = [],
    entries = [],
    themes = [],
    byFamily = new Map();
  const catalog = familyIds();
  function file(name, t) {
    if (!catalog.has(name) || byFamily.has(name)) return [];
    const f = families.length;
    byFamily.set(name, f);
    families.push([familyTitle(name), t, name]);
    for (const id of catalog.get(name)) {
      const a = loadAtom(id);
      if (!["definition", "statement", "object", "construction", "technique", "representation"].includes(a.kind)) continue;
      entries.push([id, plainTitle(id), a.kind, subjects[t]?.title ?? "Techniques", +shown.has(id), [], [], f, []]);
    }
    return [f];
  }
  for (const [subject, h, names] of fields) {
    const t = subjects.findIndex((x) => x.id === subject);
    const list = names.flatMap((name) => file(name, t));
    if (list.length) themes.push([t, h, list]);
  }
  // Catalogue families can arrive before a chapter is written. Use the subject
  // of the cluster, not the first family that happens to share a prefix.
  const subjectsByKey = {
    grp: "groups",
    ring: "rings",
    mod: "rings",
    fld: "fields",
    lin: "linear",
    nt: "numbers",
    comb: "combinatorics",
    ana: "analysis",
    prob: "probability",
    geo: "geometry",
    top: "topology",
    phys: "physics",
    alg: "algebra",
    cat: "categories",
    logic: "logic",
    set: "logic",
    chem: "chemistry",
  };
  const further = new Map();
  for (const name of catalog.keys()) {
    if (byFamily.has(name)) continue;
    if (name === "techniques") {
      file(name, -1);
      continue;
    }
    const key = subjectOf(catalog.get(name)[0]).key;
    const id = subjectsByKey[key] ?? "other";
    let t = subjects.findIndex((x) => x.id === id);
    if (t < 0) t = subjects.push({ id, title: id === "chemistry" ? "Chemistry" : "Other subjects", n: 0 }) - 1;
    if (!further.has(t)) further.set(t, []);
    further.get(t).push(...file(name, t));
  }
  for (const [t, list] of further) themes.push([t, "Further themes", list]);
  const index = new Map(entries.map(([id], i) => [id, i]));
  for (const [i, e] of entries.entries()) {
    const atoms = [loadAtom(e[0]), ...incoming(e[0]).proofs.slice(0, 1).map(loadAtom)];
    e[8] = [
      ...new Set(
        atoms.flatMap((a) => (a.requires ?? []).map((r) => r && index.get(home(r.atom))).filter((j) => Number.isInteger(j) && j !== i)),
      ),
    ];
    if (atoms.some((a) => !a.requires)) e[9] = 1;
  }
  for (const [i, e] of entries.entries()) {
    const seen = new Set(),
      on = new Set();
    function visit(j) {
      if (seen.has(j)) return;
      seen.add(j);
      const x = entries[j];
      if (x[4]) on.add(shown.get(x[0]));
      else {
        x[8].forEach(visit);
        if (j !== i) e[6].push(j);
      }
    }
    visit(i);
    e[5] = [...on];
  }
  const data = { subjects, readings, inquiries: chapters, ideas, entries, families, themes, lands: {} };
  Object.assign(data, worksOf(data));
  const grove = plant(data);
  if (grove.where.size !== entries.filter((e) => families[e[7]][1] >= 0).length + readings.length) throw Error("Missing leaves in the library");
  for (const wide of [0.62, 1.2, 1.75]) data.lands[wide] = Land.make(data, grove.list, wide);
  return data;
}
