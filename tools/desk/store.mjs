// What the editor decided and wrote, one JSON file for each thing, and the rules for what follows from it.
//
//   tasks/     assignments, written by Claude           replies/   Claude's answers to comments, under the comment's name
//   board/     one file: dates and costs, by Claude
//   answers/   the editor's answers to assignments      notes/     comments       verdicts/  approve, back, reject
//
// Each file has one writer, so two of them never change the same one.
import { mkdirSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

export const KINDS = ["tasks", "answers", "notes", "verdicts", "replies", "board"];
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
  if (text.review !== "read") lacks.push(REVIEW[text.review]);
  return { lean: { state: lacks.some((l) => proof.includes(l)) ? "open" : own || used ? "done" : "none", says: proof }, astra: { state: text.review === "read" ? "done" : "open", says: REVIEW[text.review] }, lacks };
}

/** Writes a verdict, if the rules allow it. `sure` says that the editor was told what is not finished and approves all the same. */
export function decide(store, text, verdict, { sure = false, now = new Date() } = {}) {
  const kept = store.read();
  const open = comments(text.id, kept).filter((c) => c.open).length;
  if (!["approve", "back", "reject"].includes(verdict)) throw new Refused("There is no such verdict.");
  if (verdict === "approve" && open) throw new Refused("There are open comments. Send it back with them, or delete them first.");
  if (verdict === "approve" && text.draft) throw new Refused("This is still being written, so there is nothing to approve yet.");
  if (verdict === "approve" && text.rests) throw new Refused(`This text is being reworked. ${text.rests} It comes back to you after that.`);
  if (verdict === "approve" && !sure && checks(text).lacks.length) throw new Refused(`This is not finished: ${checks(text).lacks.join(" ")}`);
  if (verdict === "back" && !open) throw new Refused("Say first what should change.");
  store.put("verdicts", text.id, { verdict, mark: text.mark, title: text.title, at: now.toISOString() });
}

/** What Claude has not been given yet, in words, and the names of what it holds. */
export function handing(kept, texts) {
  const by = Object.fromEntries(texts.map((t) => [t.id, t]));
  const fresh = (kind) => Object.entries(kept[kind]).filter(([, v]) => !v.handed).sort(([, a], [, b]) => a.at.localeCompare(b.at));
  const notes = fresh("notes"), verdicts = fresh("verdicts").filter(([id]) => !by[id] || standing(by[id], kept) !== "open"), answers = fresh("answers");
  const lines = [];
  const quote = (words) => words.trim().split("\n").map((l) => `  > ${l}`).join("\n");
  if (answers.length) lines.push("## Assignments", ...answers.map(([id, a]) => [`- ${kept.tasks[id]?.title ?? id} (\`${id}\`)${a.done ? ": done" : ""}${a.choice ? `. Chosen: ${a.choice}` : ""}`, a.words && quote(a.words)].filter(Boolean).join("\n")), "");
  if (verdicts.length) {
    lines.push("## Verdicts");
    for (const [kind, name] of [["approve", "Approved"], ["back", "Sent back"], ["reject", "Rejected"]]) {
      const some = verdicts.filter(([, v]) => v.verdict === kind);
      if (some.length) lines.push(`${name}:`, ...some.map(([id, v]) => `- ${v.title} (\`${id}\` as of \`${v.mark}\`)`));
    }
    lines.push("");
  }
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
  return { words: lines.join("\n").trim(), names: { notes: notes.map(([id]) => id), verdicts: verdicts.map(([id]) => id), answers: answers.map(([id]) => id) } };
}
