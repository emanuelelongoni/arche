import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("a set of numbers falls apart, and its image closes the gap", async ({ page }) => {
  await open(page, "/read/dev.top.connected.intervals.nobody-at-a-border");
  const [own, image] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(own).toContainText("The number 3 is missing.");
  await own.getByRole("switch", { name: "The number 3", exact: true }).click();
  await expect(own).toContainText("In one piece.");
  await expect(image).toContainText("One piece above, one piece below.");
  await own.getByRole("button", { name: "both sides of 4" }).click();
  await expect(image).toContainText("In pieces above, in one piece below.");
});

test("a route is stopped by a hole, and there is always a free one", async ({ page }) => {
  await open(page, "/read/dev.top.connected.countable-holes.more-routes-than-holes");
  const fan = page.locator(".plate").first();
  await fan.getByRole("button", { name: "one hole" }).click();
  await expect(fan).toContainText("This route is stopped.");
  await fan.getByRole("button", { name: "Go to a free one" }).click();
  await expect(fan).toContainText("This route is free.");
});

test("beside the wall the curve has every height", async ({ page }) => {
  await open(page, "/read/dev.top.connected.building.no-first-step");
  const wall = page.locator(".plate").first();
  await wall.getByRole("slider", { name: "A point of the wall" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(wall).toContainText("Your height is 0.55");
  await wall.getByRole("button", { name: "up to 0.02" }).click();
  await expect(wall).toContainText("first at about x = 0.0");
});

test("on a line nobody overtakes, and in a field anybody can", async ({ page }) => {
  await open(page, "/read/dev.top.connected.components.people-who-never-meet");
  const people = page.locator(".plate").first();
  await people.getByRole("slider", { name: /Anna/ }).focus();
  for (let i = 0; i < 40; i++) await page.keyboard.press("ArrowRight");
  await expect(people).toContainText("Anna, Ben, Clara. This is one order of six.");
  await people.getByRole("button", { name: "Let Anna and Ben jump" }).click();
  await expect(people).toContainText("Ben, Anna, Clara.");
  await people.getByRole("button", { name: "in a field" }).click();
  await expect(people).toContainText("In the plane nothing stops them.");
});

test("one number would need both colours", async ({ page }) => {
  await open(page, "/read/dev.top.connected.golomb.what-colour-has-thirty");
  const rows = page.locator(".plate").first();
  await expect(rows).toContainText("30 would have to be green and orange.");
  await rows.getByRole("button", { name: "two rows that meet" }).click();
  await expect(rows).toContainText("The two rows meet at 11.");
});

test("a rotation is carried to another axis", async ({ page }) => {
  await open(page, "/read/dev.top.connected.group.small-steps");
  const globe = page.locator(".plate").first();
  await expect(globe).toContainText("gng⁻¹ is another rotation.");
  await globe.getByRole("button", { name: "upright" }).click();
  await expect(globe).toContainText("Here gng⁻¹ = n.");
});
