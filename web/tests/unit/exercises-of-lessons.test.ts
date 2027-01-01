// "Exercise 17" in an atom that was cut out of a lesson leads to that exercise.
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";

const { linkExercises, loadAtom } = await import("../../lib/repo.ts");
const { atomBody } = await import("../../lib/render.ts");
const HERE = "lessons/groups/cosets/index-two.md";

test("an exercise of the same lesson becomes a link", () => {
  assert.equal(linkExercises("as in Exercise 15(c), and Exercise 2.", HERE), "as in [[x.grp.cosets.index-two.15|Exercise 15]](c), and [[x.grp.cosets.index-two.02|Exercise 2]].");
  assert.equal(linkExercises("Exercises 1, 2 and 15 and Exercise 5 in the third", HERE), "Exercises [[x.grp.cosets.index-two.01|1]], [[x.grp.cosets.index-two.02|2]] and [[x.grp.cosets.index-two.15|15]] and [[x.grp.cosets.index-two.05|Exercise 5]] in the third");
  assert.equal(linkExercises("by Exercise 1", "lessons/groups/homomorphisms/12-simple-groups.md"), "by [[x.grp.homs.simple-groups.01|Exercise 1]]");
  assert.equal(linkExercises("by Exercise 4", "lessons/techniques/abelianise.md"), "by [[x.tech.abelianise.04|Exercise 4]]");
});

test("an exercise of another lesson leads there, or stays as it is", () => {
  assert.equal(linkExercises("Exercise 17 of [[lesson.grp.extensions.transfer]] shows it", HERE), "[[x.grp.extensions.transfer.17|Exercise 17]] shows it");
  for (const s of ["Exercise 4 of the previous lesson ([[x.grp.series.fitting-lemma.04]])", "Exercise 12 ([[x.grp.cosets.index-two.12]])", "Exercise 18(c) of lesson 01", "Exercise 99", "[[grp.a|Exercise 3]]", "Exercise 1.6"])
    assert.equal(linkExercises(s, HERE), s);
  assert.equal(linkExercises("Exercise 3", "library/sources/B.x3.10.json"), "Exercise 3");
});

test("the page of an atom has the link", () => {
  assert.match(atomBody(loadAtom("x.grp.cosets.index-two.16.solution")!.body), /<a class="ref" href="\/atom\/x\.grp\.cosets\.index-two\.15">Exercise 15<\/a>\(c\)/);
});
