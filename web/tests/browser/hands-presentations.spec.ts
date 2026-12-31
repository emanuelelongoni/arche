import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.grp.${id}`;
const press = async (plate: Locator, ...names: string[]) => {
  for (const name of names) await plate.getByRole("button", { name, exact: true }).click();
};
const set = async (plate: Locator, name: string, keys: string, times = 1) => {
  await plate.getByRole("slider", { name }).focus();
  for (let i = 0; i < times; i++) await plate.page().keyboard.press(keys);
};

test("two permutations that obey the rules give an image with six elements", async ({ page }) => {
  await open(page, read("free.von-dyck.two-short-rules"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("So no homomorphism sends the letters to these two.");
  // a = (1 2) becomes a cycle of three points
  await press(plate, "Lower point 1 of a", "Lower point 3 of a");
  await expect(plate).toContainText("Its image has 6 elements.");
  await expect(plate).toContainText("Sizes found so far: 6. There are others.");
});

test("the quaternion group closes the jaws", async ({ page }) => {
  await open(page, read("obey.hamilton.lost-minus-one"));
  const plate = page.locator(".plate").first();
  await press(plate, "Write j", "Write i");
  await expect(plate).toContainText("ji = i³j");
  await press(plate, "C₂ × C₂");
  await expect(plate).toContainText("At least 4, by this model.");
  await press(plate, "the quaternion group");
  await expect(plate).toContainText("exactly eight elements");
});

test("the table closes after twelve rows, and for (ab)⁶ it does not close", async ({ page }) => {
  await open(page, read("presentations.table.twelve-rows"));
  const plate = page.locator(".plate").first();
  const fill = plate.getByRole("button", { name: "Fill the first gap" });
  for (let i = 0; i < 40 && (await fill.isEnabled()); i++) await fill.click();
  await expect(plate).toContainText("There are 12 rows.");
  await expect(plate).toContainText("12 · 5 = 60");
  await plate.getByRole("button", { name: "(ab)6" }).click();
  for (let i = 0; i < 40 && (await fill.isEnabled()); i++) await fill.click();
  await expect(plate).toContainText("there are still gaps");
});

test("at (2, 3, 6) the group becomes infinite", async ({ page }) => {
  await open(page, read("obey.three-orders.one-number"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("has 60 elements");
  await set(plate, "The order of ab", "ArrowRight");
  await expect(plate).toContainText("infinite, just at the border");
  await set(plate, "The order of ab", "ArrowRight");
  await expect(plate).toContainText("the trace is about 2.247");
});

test("one more letter leaves no shadow", async ({ page }) => {
  await open(page, read("obey.shadowless.two-hidden-relations"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The shadow has 2 elements.");
  await plate.getByRole("group", { name: "The relator that you change" }).getByRole("button").nth(1).click();
  await press(plate, "Write b⁻¹");
  await expect(plate).toContainText("The shadow has 1 element.");
  await press(plate, "Empty this word");
  await expect(plate).toContainText("The shadow is infinite, and so is the group.");
});

test("the triangle tells a² = b³ and a² = b⁵ apart", async ({ page }) => {
  await open(page, read("free.tietze.over-the-pass"));
  const plate = page.locator(".plate").first();
  await press(plate, "Count the homomorphisms onto S₄");
  await expect(plate).toContainText("So far the numbers agree.");
  await press(plate, "a² = b³ and a² = b⁵", "Count the homomorphisms onto D₃");
  await expect(plate).toContainText("onto D₃ are 6 and 0");
});

test("in the false street only one rule is broken", async ({ page }) => {
  await open(page, read("obey.lamps.million-rules"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The rule R₂ holds.");
  await set(plate, "The distance k of the rule", "ArrowRight", 3);
  await expect(plate).toContainText("The rule R₅ is broken.");
  await expect(plate).toContainText("▲ ● ■ if the upper one comes first, and ■ ▲ ● if the lower one comes first");
});

test("round the circle the primes fall until 2", async ({ page }) => {
  await open(page, read("free.higman-relations-no-finite-quotients.four-in-a-circle"));
  const plate = page.locator(".plate").first();
  await press(plate, "43");
  await expect(plate).toContainText("The prime divisors of 14 are 2 and 7, all smaller than 43.");
  await press(plate, "Begin again", "47");
  await expect(plate).toContainText("after 23 steps");
  await press(plate, "23", "11", "5");
  await expect(plate).toContainText("The only prime divisor of 4 is 2, and it is smaller than 5.");
  await press(plate, "2");
  await expect(plate).toContainText("You came as far as 47, 23, 11, 5, 2.");
});
