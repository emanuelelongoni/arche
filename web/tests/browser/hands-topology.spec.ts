import { expect, test, type Locator, type Page } from "@playwright/test";

/** The plates of a reading in which this button or group stands. */
const plates = async (page: Page, id: string, label: string) => {
  await page.goto(`/read/${id}`);
  return page.locator(".plate", { has: page.getByRole("group", { name: label }) });
};
const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();

test("pixels: the partners obey the fourth rule, the neighbours do not", async ({ page }) => {
  const plate = await plates(page, "dev.top.nearness.axioms.all-around", "The set N");
  await expect(plate).toContainText("The fourth rule breaks at 2, 7 and 8.");
  await press(plate, "itself and its partner: 0 with 1, 2 with 3, …");
  await expect(plate).toContainText("The fourth rule holds for this N, and U is open.");
  await press(plate, "1");
  await press(plate, "9");
  await press(plate, "6");
  await expect(plate).toContainText("The fourth rule holds");
  await press(plate, "7");
  await press(plate, "8");
  await expect(plate).toContainText("N lies around each of its pixels. It is open.");
});

test("the reader's own set goes from the closure to the game, and one set gives fourteen", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.touching.from-outside", "Your set A");
  await expect(all).toHaveCount(2);
  const [three, game] = [all.nth(0), all.nth(1)];
  await expect(three).toContainText("neither open nor closed");
  await press(game, "Show all that can come up");
  await expect(game).toContainText("6 different sets. That is all that your set gives.");
  await press(three, "with a hole");
  await press(three, "The number 4: out");
  await press(three, "Between 4 and 5: nothing");
  await press(three, "Between 4 and 5: all numbers");
  await expect(three).toContainText("The boundary contains the whole interval from 4 to 5");
  await press(three, "The number 4: in");
  await press(three, "Between 3 and 4: nothing");
  await press(three, "Between 3 and 4: all numbers");
  await press(three, "Between 3 and 4: the fractions");
  await press(three, "The number 0: out");
  await press(game, "Add what touches");
  await press(game, "Swap");
  await expect(game).toContainText("3 different sets so far.");
  await press(game, "Show all that can come up");
  await expect(game).toContainText("14 different sets. More is not possible");
});

test("arrows make a space: the second law adds one, and one cannot go alone", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.preorders.arrows-between-points", "The arrows of your space");
  await expect(all).toHaveCount(3);
  const first = all.nth(0);
  await expect(first).toContainText("6 open sets");
  // A key that comes before the page is alive is lost, so it is pressed again.
  await expect(async () => {
    await first.getByRole("button", { name: "Arrow from 2 to 3" }).press("Enter");
    await expect(first).toContainText("The second law has added 1 ≤ 3.", { timeout: 500 });
  }).toPass();
  await first.getByRole("button", { name: "Arrow from 1 to 3" }).press("Enter");
  await expect(first).toContainText("This arrow cannot go alone.");
  await expect(all.nth(2)).toContainText("6 different topologies of the 29");
  await press(all.nth(1), "3");
  await expect(all.nth(1)).toContainText("It converges to 1, 2 and 3.");
});

test("a family on three points, and a list of all primes", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.base-criterion.a-few-sets", "Your family");
  await expect(all.nth(0)).toContainText("No member around 2 fits into the intersection {2}.");
  await expect(all.nth(1)).toContainText("One intersection had to be added: {2}.");
  await press(all.nth(0), "{2}");
  await expect(all.nth(0)).toContainText("Your family is a base.");
  await expect(all.nth(1)).toContainText("No intersection was missing.");
  const primes = page.locator(".plate", { has: page.getByRole("group", { name: "All primes, supposedly" }) });
  for (const p of ["7", "11", "13"]) await press(primes, p);
  await expect(primes).toContainText("P(1, 30030) contains 30031 = 59 · 509.");
});

test("figures of strokes: digits that are one space", async ({ page }) => {
  const plate = await plates(page, "dev.top.nearness.homeomorphism-tests.the-same-space", "Your figure");
  await expect(plate).toContainText("The 4 is the same space as the 3.");
  await press(plate, "Begin with the 6");
  await expect(plate).toContainText("The 6 is the same space as the 9.");
  await press(plate, "Begin with the 8");
  await expect(plate).toContainText("No other digit is the same space as the 8.");
  await plate.getByRole("button", { name: "The stroke in the middle" }).press("Enter");
  await expect(plate).toContainText("No other digit is the same space as the 0.");
});
