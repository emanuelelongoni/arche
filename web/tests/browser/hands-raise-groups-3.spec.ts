import { expect, test } from "@playwright/test";
import { open } from "./plates";

const COSETS = "/read/dev.grp.cosets.lagrange.equal-cosets";

test("the rectangle can be spoiled, the square fills the ring", async ({ page }) => {
  await open(page, COSETS);
  const plate = page.locator(".plate").filter({ has: page.getByRole("group", { name: "Point at a free place" }) });
  await expect(plate).toContainText("Your move.");
  await plate.getByRole("button", { name: "5, free", exact: true }).click();
  await expect(plate).toContainText("You win.");
  await expect(plate).toContainText("But 0 and 6 are taken.");
  await plate.getByRole("button", { name: "the square" }).click();
  for (const x of ["5, free", "1, free"]) await plate.getByRole("button", { name: x, exact: true }).click();
  await expect(plate).toContainText("The ring is full. I win.");
});

test("a piece is mended until it clashes nowhere, and comes back later", async ({ page }) => {
  await open(page, COSETS);
  const own = page.locator(".plate").filter({ has: page.getByRole("group", { name: "The marks of your piece" }) });
  await expect(own).toContainText("It clashes at 1 of 10 free places.");
  for (const x of [9, 6]) await own.getByRole("button", { name: `Put ${x} into the piece` }).click();
  await expect(own).toContainText("Room at every free place.");
  await expect(own).toContainText("{0, 3, 6, 9}");
  const stuck = page.locator(".plate").filter({ has: page.getByRole("group", { name: "Lay a copy where one fits" }) });
  await stuck.getByRole("button", { name: "3, a copy fits", exact: true }).click();
  await expect(stuck).toContainText("Nothing fits any more. 2 copies lie.");
  await stuck.getByRole("button", { name: "your piece" }).click();
  for (const x of [1, 2]) await stuck.getByRole("button", { name: `${x}, a copy fits`, exact: true }).click();
  await expect(stuck).toContainText("at 4 places, these included");
});

test("six elements with which two copies fill", async ({ page }) => {
  await open(page, COSETS);
  const plate = page.locator(".plate").filter({ has: page.getByRole("group", { name: "Your six elements" }) });
  await expect(plate).toContainText("No second copy fits.");
  await plate.getByRole("button", { name: "(1 2)(3 4), chosen" }).click();
  await expect(plate).toContainText("1 element to choose.");
});

test("the square gives three chords, the major chord twelve", async ({ page }) => {
  await open(page, COSETS);
  const plate = page.locator(".plate").filter({ has: page.getByRole("group", { name: "Begin the chord on a note" }) });
  await plate.getByRole("button", { name: "Begin on C" }).click();
  await expect(plate).toContainText("Begun on C: C, E and G.");
  await plate.getByRole("button", { name: "Try all the others, silently" }).click();
  await expect(plate).toContainText("12 different chords.");
  await plate.getByRole("button", { name: "the square" }).click();
  await plate.getByRole("button", { name: "0, C", exact: true }).click();
  await plate.getByRole("button", { name: /^3, D♯/ }).click();
  await expect(plate).toContainText("The same chord as on C.");
  await plate.getByRole("button", { name: "Try all the others, silently" }).click();
  await expect(plate).toContainText("3 different chords.");
});

test("what was laid with one piece is not kept for another", async ({ page }) => {
  await open(page, COSETS);
  const own = page.locator(".plate").filter({ has: page.getByRole("group", { name: "The marks of your piece" }) });
  const stuck = page.locator(".plate").filter({ has: page.getByRole("group", { name: "Lay a copy where one fits" }) });
  await stuck.getByRole("button", { name: "your piece" }).click();
  for (const x of [1, 2, 6, 7, 8]) await stuck.getByRole("button", { name: `${x}, a copy fits`, exact: true }).click();
  await expect(stuck).toContainText("6 copies lie");
  await own.getByRole("button", { name: "1, free, but", exact: false }).or(own.getByRole("button", { name: "1, free, with room", exact: true })).first().click();
  await expect(stuck).toContainText("1 copy so far.");
  await own.getByRole("button", { name: "permutations of 1, 2, 3" }).click();
  await expect(stuck).toContainText("It covers 3 places.");
  const chord = page.locator(".plate").filter({ has: page.getByRole("group", { name: "Begin the chord on a note" }) });
  await chord.getByRole("button", { name: "your piece" }).click();
  await expect(chord).toContainText("On C the chord is C, C♯ and D♯.");
});
