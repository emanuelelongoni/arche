// The search on the library itself. How good it is on many questions says `npm run eval:search`.
import "../../scripts/hooks.mjs";
import { strict as assert } from "node:assert";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

const web = path.join(import.meta.dirname, "..", "..");
const { falseClaim, FROM, index } = await import("../../lib/search/index.ts");
const { search } = await import("../../lib/search/search.ts");
const { formulasIn, partsOf, signs } = await import("../../lib/search/formula.ts");
const { distance, stem } = await import("../../lib/search/words.ts");
const { cut } = await import("../../lib/search/meaning.ts");
const first = (q: string, most = 3) => search(q, { most, typing: true }).hits.map((h) => h.doc.id);
const ids = new Set(index().docs.map((d) => d.id));

test("words that differ only in their endings or spelling are one word", () => {
  for (const [a, b] of [["cosets", "coset"], ["factorisation", "factorization"], ["colour", "color"], ["matrices", "matrix"], ["centre", "center"]]) assert.equal(stem(a), stem(b), `${a}, ${b}`);
  assert.notEqual(stem("normal"), stem("norm"));
  assert.equal(distance("lagrnage", "lagrange", 2), 1);
  assert.ok(distance("group", "module", 2) > 2);
});

test("a formula is the same however it is typed", () => {
  const same = signs("x^2+y^2=z^2").join(" ");
  for (const other of ["x^{2} + y^{2} = z^{2}", "x²+y²=z²", "x^2 + y^2 = z^2"]) assert.equal(signs(other).join(" "), same, other);
  assert.equal(formulasIn("Let $G$ be a group and $|G|=12$.").length, 2);
  for (const [q, formula, text] of [
    ["solve ax + by = c in integers", "ax + by = c", "solve in integers"],
    ["find a + b in the ring", "a + b", "find in the ring"],
    ["what is a group", undefined, "what is a group"],
  ]) {
    const parts = partsOf(q!);
    assert.equal(parts.formulas[0], formula);
    assert.equal(parts.text.replace(/\s+/g, " ").trim(), text);
  }
});

test("finds by name, by another name, with a typing error, half typed, by formula and by a question", () => {
  for (const [q, id] of [
    ["Lagrange's theorem", "grp.cosets.lagrange"],
    ["burnside's lemma", "grp.actions.orbit-counting"],
    ["lagrnage theorem", "grp.cosets.lagrange"],
    ["yoneda le", "cat.yoneda.core"],
    ["ax+by=c", "nt.division.linear-equation"],
    ["are there infinitely many primes?", "nt.primes.infinite"],
  ])
    assert.ok(first(q).includes(id), `${q}: ${first(q)}`);
});

test("an atom without a title is found", () => {
  const { docs } = index();
  assert.ok(docs.filter((d) => d.href.startsWith("/atom/")).length > 25_000);
  assert.ok(docs.every((d) => d.plain && d.href));
});

test("says what it took a word for, and says nothing about words that nobody knows", () => {
  assert.match(search("eigenvlaue").instead[0].taken, /^eigenvalues?$/);
  assert.deepEqual(search("zzzzqqq").hits, []);
  assert.deepEqual(search("").hits, []);
  // Nothing that somebody types may break it.
  for (const q of ["$", "\\frac{", "((((", "<script>alert(1)</script>", "🙂", "a".repeat(5000), "^_^", "$$$$", "|||", "\\"]) assert.ok(Array.isArray(search(q, { typing: true }).hits), q);
});

test("keeps to the kinds that are asked for", () => {
  const hits = search("sylow", { kinds: new Set(["problem"]) }).hits;
  assert.ok(hits.length > 5 && hits.every((h) => h.doc.kind === "problem"));
  // The exercises of a theorem need not say its name.
  for (const [asked, own] of [["exercises on Lagrange's theorem", "x.grp.cosets.lagrange."], ["exercises on the orbit-stabiliser theorem", "x.grp.actions.orbit-stabiliser."]]) {
    const five = search(asked).hits.slice(0, 5).map((h) => h.doc);
    assert.ok(five.filter((d) => d.kind === "problem").length >= 3 && five.some((d) => d.id.startsWith(own)), asked);
  }
  // The same where only exercises are looked through, and what is about the thing goes before what uses it.
  assert.ok(search("Lagrange's theorem", { kinds: new Set(["problem"]) }).hits[0].doc.id.startsWith("x.grp.cosets.lagrange."));
  assert.ok(search("exercises on the class equation").hits.slice(0, 3).every((h) => h.doc.id.startsWith("x.grp.actions.class-equation.")));
  assert.equal(search("exercises about ideals").hits[0].doc.id, "x.ring.maps.image-ideal");
  assert.ok(search("problems about sylow subgroups").hits.slice(0, 3).every((h) => h.doc.kind === "problem"));
});

test("every other name, and every answer in the sets for measuring, belongs to something that exists", () => {
  const { names } = JSON.parse(readFileSync(path.join(web, "data", "names.json"), "utf8")) as { names: Record<string, string[]> };
  assert.deepEqual(Object.keys(names).filter((id) => !ids.has(id)), []);
  const all = [...ids].map((id) => id.replace(/^inquiry:/, "inq:").replace(/^subject:/, "/library#"));
  const known = new Set(all);
  for (const set of ["queries", "asked"])
    for (const line of readFileSync(path.join(web, "tests", "search", `${set}.tsv`), "utf8").trim().split("\n")) {
      const [, q, want] = line.split("\t");
      for (const id of want.split(" ")) assert.ok(id.endsWith("*") ? all.some((x) => x.startsWith(id.slice(0, -1))) : known.has(id), `${q}: ${id}`);
    }
});

test("cuts a text as the model for meaning was taught", { skip: !existsSync(path.join(web, ".pack", "meaning-words.json")) && "no model: run npm run build" }, () => {
  const { model } = JSON.parse(readFileSync(path.join(web, ".pack", "meaning-words.json"), "utf8")) as { model: { vocab: Record<string, number> } };
  // What the tokenizers library of Hugging Face gives for the same text.
  assert.deepEqual(cut("Why is a Möbius-map (cyclic)?", new Map(Object.entries(model.vocab))), [101, 2339, 2003, 1037, 11240, 4173, 1011, 4949, 1006, 23750, 1007, 1029, 102]);
});

test("a false claim is never shown as if it were true", () => {
  // A name that the text marks as false is the claim.
  assert.deepEqual(falseClaim({ body: "**False: every group is abelian.** Why it is tempting. It is so for small ones." }), { said: "every group is abelian." });
  assert.deepEqual(falseClaim({ title: "Every subgroup is normal (false)", body: "Let $H$ be a subgroup. Then it is normal." }), { said: "Every subgroup is normal" });
  assert.deepEqual(falseClaim({ body: "**False statement (three primes).** \"Such a group is solvable.\" *Why it is tempting.* Two are enough." }), { said: "Such a group is solvable." });
  // A label is not the claim, and the words that call it false do not stand behind "Not true:".
  assert.deepEqual(falseClaim({ title: "Normality is not transitive", body: "*The false claim*\n\n\"Normality is transitive.\" This is [[x.y]] turned round.\n\n*Why it is tempting*\n\nIt looks so." }), { name: "Normality is not transitive", claim: "Normality is transitive." });
  assert.deepEqual(falseClaim({ title: "Zero and monic", body: "The following claim is false. Every polynomial is monic." }), { name: "Zero and monic", claim: "Every polynomial is monic." });
  assert.deepEqual(falseClaim({ title: "One group for each", body: "*Claim.* Two such groups are equal." }), { name: "One group for each", claim: "Two such groups are equal." });
  // A beginning may be true, and says so by `cut`.
  assert.equal(falseClaim({ title: "Orders", body: `Let $n\\ge1$. ${"One carries out a multiplication. ".repeat(12)}Then they all agree.` }).cut, true);
  // Any other name may even be the truth, so nothing is said about it.
  assert.deepEqual(falseClaim({ title: "Not every extension splits", body: "Every extension splits." }), { name: "Not every extension splits", claim: "Every extension splits." });
  const claims = index().docs.filter((d) => d.kind === "refuted-claim");
  assert.ok(claims.length > 2000);
  assert.deepEqual(claims.filter((d) => /^(?:false|refuted)\b/i.test(d.plain) || !d.plain.trim()).map((d) => d.id), []);
  for (const d of claims) assert.ok(d.lead || d.claim, d.id);
  // What stands behind "Not true:" is the whole claim: no label of its own, no beginning that may be true, no comment on it.
  const said = claims.filter((d) => !d.cut && d.lead !== FROM).map((d) => [d.id, d.claim ?? d.name]);
  assert.deepEqual(said.filter(([, s]) => /^\W*(?:the |this |a )?(?:following )?(?:false |refuted )?(?:claim|statement|assertion|implication|converse)\b(?! that)|\b(?:is|also) false[.:]|why it is tempting|\bneed not be normal|[…:]$/i.test(s)), []);
  assert.deepEqual(index().docs.filter((d) => d.lead && /^\W*(?:the )?(?:false )?claim\W*$/i.test(d.plain)).map((d) => d.id), []);
});

test("whoever asks why gets theorems, and whoever asks whether may get a false claim", () => {
  const kinds = (q: string) => search(q, { most: 10, typing: true }).hits.map((h) => h.doc.kind);
  for (const q of ["why is every group of prime order cyclic", "why is every subgroup of a cyclic group cyclic"]) assert.ok(kinds(q).filter((k) => k === "refuted-claim").length < 2, q);
  assert.ok(kinds("is every abelian group cyclic").slice(0, 4).includes("refuted-claim"));
  assert.equal(kinds("counterexamples about continuous functions")[0], "refuted-claim");
});

test("the star of a C*-algebra stays in a title that is found", () => {
  const found = index().docs.find((d) => d.id === "ana.cstar.representation")!;
  assert.match(found.plain, /^Every C\*-algebra/);
  assert.match(found.name, /^Every C\*-algebra/);
  assert.ok(first("C*-algebra operators", 10).includes("ana.cstar.representation"));
  assert.deepEqual(index().docs.filter((d) => /\*\*/.test(d.plain)).map((d) => d.id), []);
});
