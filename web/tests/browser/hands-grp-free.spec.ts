import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a word is written, and its pair struck out", async ({ page }) => {
  await open(page, "/read/dev.grp.free.reduced-words.dead-ends");
  const plate = page.locator(".plate").first();
  await expect(plate.getByRole("button", { name: /Strike out the pair/ }).first()).toBeVisible();
});

test("two commands that do not commute, and the harm of sorting", async ({ page }) => {
  await open(page, "/read/dev.grp.free.universal-property.two-commands");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The second one also exchanges");
  await plate.getByRole("button", { name: "Empty" }).click();
  await expect(plate).toContainText("this time the square stands the same");
});

test("a tree on the plan is chosen, and a ring is refused", async ({ page }) => {
  await open(page, "/read/dev.grp.free.basis-from-spanning-tree.even-words");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("so it is in the subgroup");
  await plate.getByRole("button", { name: "Arrow b from point 1 to point 2" }).focus();
  await page.keyboard.press("Enter");
  await expect(plate).toContainText("a ring would be closed");
  await plate.getByRole("button", { name: "Three points" }).click();
  await expect(plate).toContainText("2 thick arrows join");
});

test("pairs that are lost", async ({ page }) => {
  await open(page, "/read/dev.grp.free.hopfian.no-pair-lost");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("All 36 pairs come out");
  await plate.getByRole("group", { name: "Words to try" }).getByRole("button").nth(1).click();
  await expect(plate).toContainText("Only 18 of the 36 pairs");
});

test("squared paper of ten by ten needs 101", async ({ page }) => {
  await open(page, "/read/dev.grp.free.schreier-index-formula.ten-by-ten");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "10 × 10" }).click();
  await expect(plate).toContainText("so 101 are outside");
});

test("two words on one line or on two", async ({ page }) => {
  await open(page, "/read/dev.grp.letters.one-relation.same-twelve");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("They lie on different lines.");
  await plate.getByRole("button", { name: /^v =/ }).click();
  await plate.getByRole("button", { name: "Empty" }).click();
  await expect(plate).toContainText("The equation holds.");
});

test("a pair is struck out over the top of the ring", async ({ page }) => {
  await open(page, "/read/dev.grp.free.conjugacy-in-free-groups.round-a-ring");
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "Strike out this pair" }).focus();
  await page.keyboard.press("Enter");
  for (let i = 0; i < 3; i++) await plate.getByRole("button", { name: "Turn the second ring" }).click();
  await expect(plate).toContainText("so the words are conjugate");
  await plate.getByRole("button", { name: "Pair 2" }).click();
  for (let i = 0; i < 3; i++) await plate.getByRole("button", { name: "Turn the second ring" }).click();
  await expect(plate).toContainText("So the words are not conjugate.");
});

test("a matrix is undone letter by letter", async ({ page }) => {
  await open(page, "/read/dev.grp.free.ping-pong.four-jumps");
  const plate = page.locator(".plate").first();
  const letters = plate.getByRole("group", { name: "Multiply from the left" }).getByRole("button");
  for (const i of [1, 3, 1, 2]) await letters.nth(i).click();
  await expect(plate).toContainText("So the hidden word was");
});

test("each word has an arc inside the arc of its beginning", async ({ page }) => {
  await open(page, "/atom/grp.free.ping-pong");
  const plate = page.locator(".plate", { hasText: "The inner ring shows" });
  await expect(plate).toContainText("within 40 degrees");
  await plate.getByRole("group", { name: "Go on with the word" }).getByRole("button").nth(1).click();
  await expect(plate).toContainText("within 10 degrees");
});
