import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, holds: string) => page.locator(".plate", { has: page.locator(holds) });

test("clocks on the tyre do not change what a round trip measures", async ({ page }) => {
  await open(page, "/read/dev.top.cohomology.universal.a-day-ahead");
  const table = plate(page, "svg.tyre").first();
  await expect(table.locator(".big")).toHaveText("1 + 1 + 0 = 2");
  await table.getByRole("button", { name: /^Town 3\./ }).first().click();
  await expect(table.locator(".big")).toHaveText("1 + 2 − 1 = 2");
  await table.getByRole("button", { name: "around a field" }).click();
  await expect(table).toContainText("Around a field the sum is 0, whatever you do.");
});

test("the total of a product ignores the clocks, and a river has to close", async ({ page }) => {
  await open(page, "/read/dev.top.cohomology.cup.width-and-height");
  const product = plate(page, "svg.tyre").first();
  const total = await product.locator(".big").innerText();
  await product.getByRole("button", { name: /^Town 2\./ }).first().click();
  await expect(product.locator(".big")).toHaveText(total);
  await open(page, "/read/dev.top.cohomology.duality.mills-and-streams");
  const river = plate(page, "svg.tyre").first();
  await river.getByRole("button", { name: "nothing yet" }).click();
  await expect(river).toContainText("Your river has not left its first mill.");
  await river.getByRole("button", { name: /^To the field/ }).first().click();
  await expect(river).toContainText("Your river is still open.");
});

test("the tongs show the currents that go through them", async ({ page }) => {
  await open(page, "/read/dev.ana.forms.winding.tongs-around-a-cable");
  const tongs = plate(page, "svg.wires");
  await expect(tongs).toContainText("The display shows 3.");
  await tongs.getByRole("button", { name: "around both" }).click();
  await expect(tongs).toContainText("The display shows 1.");
  await tongs.getByRole("button", { name: "around none" }).click();
  await expect(tongs).toContainText("The display shows 0.");
});

test("the needle in the cloth, with fixed ends and torn off", async ({ page }) => {
  await open(page, "/read/dev.top.degree.degree.needle-through-the-cloth");
  const cloth = plate(page, "svg.cloth");
  await expect(cloth).toContainText("3 layers, with the sum 1.");
  await cloth.getByRole("button", { name: "torn off on the right" }).click();
  await expect(cloth).toContainText("with the sum 0.");
});

test("the arrow turns as often as the zeros inside the circle say", async ({ page }) => {
  await open(page, "/read/dev.top.intersections.poincare-hopf.calm-places");
  const field = plate(page, "svg.windfield");
  await expect(field).toContainText("The arrow turns once against the clock.");
  const size = field.getByRole("slider", { name: "The size of the circle" });
  await size.focus();
  for (let i = 0; i < 10; i++) await page.keyboard.press("ArrowRight");
  await expect(field).toContainText("The arrow does not turn in all.");
  await expect(field).toContainText("1 with +1 and 1 with −1, so the sum is 0.");
});

test("four bars go round on one circle or on two", async ({ page }) => {
  await open(page, "/read/dev.geo.manifolds.regular-value.four-bars");
  const bars = plate(page, "svg.linkage");
  await expect(bars).toContainText("The positions form one circle.");
  await bars.getByRole("button", { name: "a wiper" }).click();
  await expect(bars).toContainText("The positions form two circles.");
  const crank = bars.getByRole("slider", { name: "The end of the crank" });
  const before = await crank.getAttribute("aria-valuetext");
  await crank.focus();
  await page.keyboard.press("ArrowRight");
  await expect(crank).not.toHaveAttribute("aria-valuetext", before!);
  await bars.getByRole("button", { name: "Take it apart and join it on the other circle" }).click();
  await expect(bars).toContainText("The positions form two circles.");
  const frame = bars.getByRole("spinbutton", { name: "The length of the frame" }).or(bars.getByRole("slider", { name: "The length of the frame" }));
  await frame.focus();
  await bars.getByRole("button", { name: "a parallelogram" }).click();
  await expect(bars).toContainText("In that position the curve crosses itself");
});
