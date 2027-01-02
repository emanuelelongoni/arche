// What the editor decided and wrote, one JSON file for each thing, and the rules for what follows from it.
//
//   tasks/     assignments, written by Claude           replies/   Claude's answers to comments, under the comment's name
//   board/     one file: dates and costs, by Claude
//   answers/   the editor's answers to assignments      notes/     comments       verdicts/  approve, back, reject
//   releases/  what the editor lets go online, one yes for each list
//   matters/   what is still to verify and no record says, by Claude (gaps.mjs)
//   wishes/    the editor on what is still to verify: do this text first, or this matter is settled
//
// Each file has one writer, so two of them never change the same one.
import { mkdirSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

export const KINDS = ["tasks", "answers", "notes", "verdicts", "replies", "board", "releases", "matters", "wishes"];
const NAME = /^[A-Za-z0-9_][\w.~-]{0,180}$/;
const file = (id) => id.replaceAll(":", "~");
export const sane = (kind, id) => KINDS.includes(kind) && typeof id === "string" && NAME.test(file(id));

export class Store {
  constructor(folder) {
    this.folder = folder;
    for (const kind of KINDS) mkdirSync(join(folder, kind), { recursive: true });
  }

  /** Everything of one kind, by name. A file that is being written or is broken is left out, not lost. */
  all(kind) {
    const found = {};
    for (const name of readdirSync(join(this.folder, kind))) {
      if (!name.endsWith(".json")) continue;
      try {
        found[name.slice(0, -5).replaceAll("~", ":")] = JSON.parse(readFileSync(join(this.folder, kind, name), "utf8"));
      } catch { /* read again at the next change */ }
    }
    return found;
  }

  put(kind, id, value) {
    if (!sane(kind, id) || !value || typeof value !== "object" || Array.isArray(value)) throw new Refused("That is not a name the desk can keep.");
    const path = join(this.folder, kind, `${file(id)}.json`);
    writeFileSync(`${path}.new`, `${JSON.stringify(value, null, 2)}\n`);
    renameSync(`${path}.new`, path);
  }

  drop(kind, id) {
    if (!sane(kind, id)) throw new Refused("That is not a name the desk can keep.");
    rmSync(join(this.folder, kind, `${file(id)}.json`), { force: true });
  }

  read() {
    return Object.fromEntries(KINDS.map((kind) => [kind, this.all(kind)]));
  }
}

/** Something the rules do not allow. Its message is shown to the editor. */
export class Refused extends Error {}

/** The comments on a text, the oldest first, each with Claude's reply. A comment is open until a reply settles it. */
export function comments(id, kept) {
  return Object.entries(kept.notes)
    .filter(([, note]) => note.text === id)
    .map(([name, note]) => ({ ...note, name, reply: kept.replies[name] ?? null, open: !kept.replies[name]?.settles }))
    .sort((a, b) => a.at.localeCompare(b.at));
}

/**
 * Where a text stands: "approved", "back", "rejected" or "open". A comment always asks for a change, so a text with an
 * open one is never approved. An approval or a refusal holds for the text as it was read (`mark`), not for a later one.
 */
export function standing(text, kept) {
  const verdict = kept.verdicts[text.id];
  const open = comments(text.id, kept).filter((c) => c.open).length;
  if (verdict?.verdict === "back" && open) return "back";
  if (verdict?.mark !== text.mark || open) return "open";
  return { approve: "approved", reject: "rejected" }[verdict.verdict] ?? "open";
}

const REVIEW = {
  read: "Astra's review is finished, and Claude's corrections are settled.",
  unread: "Astra has not reviewed it yet.",
  reading: "Astra is reviewing it now.",
  talk: "Astra and Claude are still settling what the review found.",
  changed: "It has changed since Astra's last review.",
};
const count = (x, one, more = `${one}s`) => `${x} ${x === 1 ? one : more}`;

/** How far a text has been checked: what Lean has certified, where Astra's review stands, and what is still missing. */
export function checks(text) {
  const { claims = 0, open = 0, used = 0, bare = [] } = text.lean ?? {}, own = claims + open, proof = [], lacks = [];
  if (!text.lean) proof.push("Not counted yet.");
  else if (!own && !used) proof.push("Nothing in this text is certified in Lean.");
  if (own) proof.push(open ? `${open} of its ${count(own, "own claim")} ${open === 1 ? "has" : "have"} no Lean certificate yet.` : `${own === 1 ? "Its one claim is" : `All ${own} claims of its own are`} certified in Lean.`);
  if (open) lacks.push(proof.at(-1));
  if (used) proof.push(bare.length ? `${bare.length} of the ${count(used, "theorem")} it takes from the library ${bare.length === 1 ? "has" : "have"} no Lean certificate: ${bare.map((b) => b.title).join("; ")}.` : `${used === 1 ? "The theorem it takes from the library is" : `All ${used} theorems it takes from the library are`} certified in Lean.`);
  if (bare.length) lacks.push(proof.at(-1));
  if (text.lean?.unlisted) lacks.push("Claude has not listed yet which of its own claims need a Lean certificate.");
  if (text.beyond) return { lean: { state: open || bare.length ? "open" : own || used ? "done" : "none", says: proof }, astra: text.review === "read" ? { state: "done", says: "Astra's review is finished. It is not asked about this field any more." } : { state: "none", says: "Astra is not asked about this field. You are its reviewer." }, lacks };
  if (text.review !== "read") lacks.push(REVIEW[text.review]);
  if (text.house === false) lacks.push("Claude has not read it for the house style yet.");
  return { lean: { state: text.lean?.unlisted || lacks.some((l) => proof.includes(l)) ? "open" : own || used ? "done" : "none", says: proof }, astra: { state: text.review === "read" ? "done" : "open", says: REVIEW[text.review] }, lacks };
}

/** Writes a verdict, if the rules allow it. `sure` says that the editor was told what is not finished and approves all the same. */
export function decide(store, text, verdict, { sure = false, how = "listed", now = new Date() } = {}) {
  const kept = store.read();
  const open = comments(text.id, kept).filter((c) => c.open).length;
  if (!["approve", "back", "reject"].includes(verdict)) throw new Refused("There is no such verdict.");
  if (verdict === "approve" && open) throw new Refused("There are open comments. Send it back with them, or delete them first.");
  if (verdict === "approve" && text.draft) throw new Refused("This is still being written, so there is nothing to approve yet.");
  if (verdict === "approve" && text.rests) throw new Refused(`This text ${text.trust ? "waits for proofs" : "is being reworked"}. ${text.rests} It comes back to you after that.`);
  if (verdict === "approve" && !sure && checks(text).lacks.length) throw new Refused(`This is not finished: ${checks(text).lacks.join(" ")}`);
  if (verdict === "back" && !open) throw new Refused("Say first what should change.");
  store.put("verdicts", text.id, { verdict, how: how === "read" ? "read" : "listed", mark: text.mark, title: text.title, at: now.toISOString() });
}

/** The text as this editor meets it: one that they judged or commented on before comes back to them, whatever its route. */
export const again = (text, kept) => (kept.verdicts[text.id] || comments(text.id, kept).length ? { ...text, asked: true, again: true } : text);

/** Whether nothing is missing but the reading for the house style. */
const settled = (text) => !text.draft && !text.rests && !checks({ ...text, house: true }).lacks.length;

/**
 * How a finished text may go online, or null if it may not yet: "read" on its page or "listed" by the editor's approval,
 * "batch" when every drawn text of its batch is approved and no comment on the batch is open, "automatic" by its route.
 * What lies beyond mathematics never goes by itself: an approval there is a judgement for Claude, not a yes to a release.
 * docs/releases/README.md says what each means. A drawn text that is not at the desk any more is online already.
 */
export function passes(text, kept, texts) {
  const stands = standing(text, kept), talked = (t) => comments(t.id, kept).some((c) => c.open);
  if (text.beyond || talked(text)) return null;
  // The editor's own approval stands in for the reading for the house style, and for nothing else that is missing.
  // An approval from before the desk kept how it was given counts as the weaker one.
  if (stands === "approved" && (text.ready || settled(text))) return kept.verdicts[text.id].how ?? "listed";
  if (!text.ready) return null;
  if (stands !== "open" || text.asked) return null;
  if (text.route === "automatic") return "automatic";
  if (!text.batch) return null;
  const batch = texts.filter((t) => t.batch === text.batch);
  return batch.some((t) => t.asked) && batch.every((t) => !talked(t) && (!t.asked || standing(t, kept) === "approved")) ? "batch" : null;
}

/** The next release: everything that may go online now. `beside` are exercises, which have no page at the desk. */
export function release(kept, texts, beside = []) {
  return [...texts.map((t) => ({ ...t, how: passes(t, kept, texts) })), ...beside.map((t) => ({ ...t, how: t.ready ? "automatic" : null }))]
    .filter((t) => t.how).map(({ id, mark, title, how, route, why, needs = [], code = false }) => ({ id, mark, title, how, route, why, needs, code }));
}

/**
 * What a release would bring besides texts, in groups: families of the library's entries, the technique pages, the site
 * itself. `given` says whether the editor has marked the group as it is now, and whether Claude has that already.
 */
export function offered(kept, groups = []) {
  const yes = new Map(Object.values(kept.releases).flatMap((r) => r.texts.map((t) => [`${t.id} ${t.mark}`, r.handed ? "handed" : "marked"])));
  return groups.map((g) => ({ ...g, given: yes.get(`${g.id} ${g.mark}`) ?? null }));
}

/** For each text of the release, what it links to that is neither online nor on its way: it cannot go online before that. */
export function waits(list, groups = []) {
  const going = new Map([...groups.filter((g) => g.given).map((g) => [g.id, []]), ...list.map((t) => [t.id, t.needs ?? []])]);
  return Object.fromEntries(list.map((t) => {
    const seen = new Set([t.id]), missing = new Set();
    for (const id of seen) for (const other of going.get(id)) going.has(other) ? seen.add(other) : missing.add(other);
    return [t.id, [...missing]];
  }).filter(([, missing]) => missing.length));
}

/**
 * One yes for a release. It covers exactly the list that the editor saw; if that has changed since, they look again.
 * `chosen` are the groups that they marked. Groups never go without that, although their route is automatic.
 */
export function letGo(store, seen, texts, beside, { groups = [], chosen = [], made = null, now = new Date() } = {}) {
  const list = release(store.read(), texts, beside), offers = offered(store.read(), groups), name = (t) => `${t.id} ${t.mark} ${t.how}`;
  const marked = offers.filter((g) => g.given === "marked" || chosen.some((c) => c.id === g.id && c.mark === g.mark));
  if (chosen.some((c) => !marked.some((g) => g.id === c.id))) throw new Refused("A group has changed while you looked at it. Look at it again.");
  if (!list.length && !marked.length) throw new Refused("Nothing is ready to go online.");
  if (seen.map(name).sort().join() !== list.map(name).sort().join()) throw new Refused("The list has changed while you looked at it. Look at it again.");
  for (const [id, old] of Object.entries(store.all("releases"))) if (!old.handed) store.drop("releases", id);
  store.put("releases", `r${now.getTime().toString(36)}`, { at: now.toISOString(), made, texts: [...list, ...marked.map(({ id, mark, title }) => ({ id, mark, title, how: "automatic", route: "automatic" }))] });
}

/** The commits behind a release, in one line that again.mjs reads. */
const versions = (m) => `Versions: online ${m.online}, main ${m.main}, base ${m.base}, root ${m.root}, heads ${m.heads.map((h) => h.slice(0, 12)).join(" ")}`;

/** What Claude has not been given yet, in words, and the names of what it holds. */
export function handing(kept, texts) {
  const by = Object.fromEntries(texts.map((t) => [t.id, t]));
  const fresh = (kind) => Object.entries(kept[kind]).filter(([, v]) => !v.handed).sort(([, a], [, b]) => a.at.localeCompare(b.at));
  const notes = fresh("notes"), verdicts = fresh("verdicts").filter(([id]) => !by[id] || standing(by[id], kept) !== "open"), answers = fresh("answers"), releases = fresh("releases"), wishes = fresh("wishes");
  const lines = [];
  const quote = (words) => words.trim().split("\n").map((l) => `  > ${l}`).join("\n");
  for (const [, r] of releases) lines.push("## Release approved", "This list may go online, exactly as it stands: at the next 22:00 in Rome, or earlier only if I say so in words (docs/releases/README.md).", ...(r.made ? [versions(r.made)] : []), ...r.texts.map((t) => `- ${t.title} (\`${t.id}\` as of \`${t.mark}\`): ${t.how}; route ${t.route}${t.why ? `; ${t.why}` : ""}`), "");
  if (answers.length) lines.push("## Assignments", ...answers.map(([id, a]) => [`- ${kept.tasks[id]?.title ?? id} (\`${id}\`)${a.done ? ": done" : ""}${a.choice ? `. Chosen: ${a.choice}` : ""}`, a.words && quote(a.words)].filter(Boolean).join("\n")), "");
  if (verdicts.length) {
    lines.push("## Verdicts");
    for (const [kind, name] of [["approve", "Approved"], ["back", "Sent back"], ["reject", "Rejected"]]) {
      const some = verdicts.filter(([, v]) => v.verdict === kind);
      if (some.length) lines.push(`${name}:`, ...some.map(([id, v]) => `- ${v.title} (\`${id}\` as of \`${v.mark}\`)${kind === "approve" && by[id]?.beyond ? `, ${by[id].beyond}: my judgement of it, not a yes to a release or a merge` : ""}`));
    }
    lines.push("");
  }
  const wished = (wish) => wishes.filter(([, w]) => w.wish === wish);
  if (wished("first").length) lines.push("## To verify first", "These are online and not fully verified. Do them before the others:", ...wished("first").map(([id, w]) => `- ${w.title} (\`${id}\`)${w.words ? `: ${w.words}` : ""}`), "");
  if (wished("dropped").length) lines.push("## No longer first", "I take this back; they come in their turn:", ...wished("dropped").map(([id, w]) => `- ${w.title} (\`${id}\`)`), "");
  if (wished("settled").length) lines.push("## Matters I have settled", ...wished("settled").map(([id, w]) => `- \`${id.replace(/^matter\./, "")}\`: ${w.title}`), "");
  if (notes.length) {
    lines.push("## Comments");
    const pages = Map.groupBy(notes, ([, n]) => n.text ?? n.path);
    for (const [page, some] of pages) {
      lines.push(`${some[0][1].title} (\`${page}\`):`);
      for (const [id, n] of some) {
        const at = [n.spot?.kind, n.spot?.heading && `under "${n.spot.heading}"`, n.spot?.quote && `"${n.spot.quote.slice(0, 200)}"`].filter(Boolean).join(", ");
        lines.push(`- \`${id}\`${at ? ` on ${at}` : ""}\n${quote(n.words)}`);
      }
    }
    lines.push("");
  }
  return { words: lines.join("\n").trim(), names: { notes: notes.map(([id]) => id), verdicts: verdicts.map(([id]) => id), answers: answers.map(([id]) => id), releases: releases.map(([id]) => id), wishes: wishes.map(([id]) => id) } };
}
