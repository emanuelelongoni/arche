import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.top.${id}`;

test("the ant falls off where the wire ends", async ({ page }) => {
  await open(page, read("coverings.homotopy-lifting.ant-and-shadow"));
  const plate = page.locator(".plate").first();
  const slider = plate.getByRole("slider", { name: "The way of the shadow" });
  await slider.focus();
  for (let i = 0; i < 30; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("The ant has fallen off.");
  await plate.getByRole("button", { name: "for ever in both directions" }).click();
  await expect(plate).toContainText("The ant is at the height 0.00.");
});

test("two signs cancel", async ({ page }) => {
  await open(page, read("coverings.criterion.two-impossible-roots"));
  const plate = page.locator(".plate").first();
  const slider = plate.getByRole("slider", { name: "The walk of z" });
  await slider.focus();
  for (let i = 0; i < 60; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("root of z − 2: other sign; root of z + 2: other sign; their product: back");
  await plate.getByRole("button", { name: "around 2 only" }).click();
  await slider.focus();
  for (let i = 0; i < 60; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("But this walk crosses the segment.");
});

test("the directions along two full turns can be pulled together", async ({ page }) => {
  await open(page, read("sheets.rotations.belt"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("The quaternion ends at −1.");
  await plate.getByRole("button", { name: "two full turns" }).click();
  await plate.getByRole("slider", { name: "Pull the way of the directions together" }).focus();
  for (let i = 0; i < 30; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("All plates have the same directions, and those at the ends were never turned.");
});

test("counts say that you are back, the map says that you are not", async ({ page }) => {
  await open(page, read("coverings.universal.map-of-walks"));
  const plate = page.locator(".plate").first();
  for (const l of ["a", "b", "a⁻¹", "b⁻¹"]) await plate.getByRole("button", { name: l, exact: true }).click();
  await expect(plate).toContainText("The counts say that you are back. The map says that you are not.");
  for (const l of ["b", "a", "b⁻¹", "a⁻¹"]) await plate.getByRole("button", { name: l, exact: true }).click();
  await expect(plate).toContainText("The whole walk can be pulled together.");
});

test("twelve ways to keep six squares", async ({ page }) => {
  await open(page, read("coverings.classification.twelve-ways"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Way 1 of 3.");
  await plate.getByRole("button", { name: "6 squares" }).click();
  await plate.getByRole("button", { name: "way 12" }).click();
  await expect(plate).toContainText("Way 12 of 12. Allowed shifts: (6, 0), (5, 1)");
});

test("the spider writes a letter off the tree", async ({ page }) => {
  await open(page, read("coverings.graph-free.spider-on-a-cube"));
  const plate = page.locator(".plate").first();
  for (const p of [2, 4, 3, 1]) await plate.getByRole("button", { name: `to ${p}`, exact: true }).click();
  await expect(plate).toContainText("Word: s₁");
  await expect(plate).toContainText("the thread is caught");
});

test("three alike sheets, and three that are not", async ({ page }) => {
  await open(page, read("coverings.deck.no-rule-for-the-roots"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Only the symmetry that moves nothing is left.");
  await plate.getByRole("button", { name: "a: (1 2 3)" }).click();
  await plate.getByRole("button", { name: "b: (1 2 3)" }).click();
  await expect(plate).toContainText("So there are three symmetries.");
});

test("lists hang together in one piece or in two", async ({ page }) => {
  await open(page, read("sheets.closure.all-lists"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("List 123. Lists that hang together: 6.");
  await plate.getByRole("button", { name: "go along a" }).click();
  await expect(plate).toContainText("List 213.");
  await plate.getByRole("button", { name: "a = b = (1 2 3)" }).click();
  await expect(plate).toContainText("Lists that hang together: 3.");
});

test("a subgroup, its field and its covering", async ({ page }) => {
  await open(page, read("coverings.equivalence.two-lists"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Field ℂ(u + 1/u), degree 3. Space: plane of z, 3 sheets.");
  await plate.getByRole("button", { name: "u, ωu, ω²u" }).click();
  await expect(plate).toContainText("Field ℂ(u³), degree 2. Space: plane of v, 2 sheets.");
});
