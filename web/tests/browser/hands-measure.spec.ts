import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("the four boxes: what is weighed decides what is known", async ({ page }) => {
  await open(page, "/read/dev.ana.measure.generator.four-boxes");
  const plate = page.locator(".plate", { has: page.locator(".weigh") });
  await expect(plate.locator(".big")).toHaveText("10 of the 14 sets stay unknown.");
  await plate.getByRole("button", { name: "Weigh box 2", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("Your weighings decide everything.");
});

test("strips are filled by hand and by key, and a crowded set must meet its copy", async ({ page }) => {
  await open(page, "/read/dev.ana.length.no-length-inside.numbered-pieces");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Strip 1" }) });
  await plate.getByRole("button", { name: "every second one" }).click();
  await expect(plate).toContainText("They do not meet.");
  await plate.getByRole("button", { name: "Strip 2" }).click();
  await expect(plate).toContainText("They must meet");
  await plate.getByRole("button", { name: "Strip 2" }).press("Enter");
  await expect(plate).toContainText("They do not meet.");
});

test("the reader's own map goes on from the areas to the half axes", async ({ page }) => {
  await open(page, "/read/dev.ana.lebesgue.linear.slanted-cat");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "The image of (1, 0)" }) });
  await plates.nth(0).getByRole("button", { name: "all onto one line" }).click();
  await expect(plates.nth(0)).toContainText("all areas become 0");
  await expect(plates.nth(1)).toContainText("their product is 0.00");
  await plates.nth(0).getByRole("button", { name: "a mirror" }).click();
  await plates.nth(1).getByRole("slider", { name: "The image of (1, 0)" }).press("ArrowLeft");
  await expect(plates.nth(0)).toContainText("multiplies every area by 1.10");
});

test("the reader's own block: three verdicts, and the caps say why", async ({ page }) => {
  await open(page, "/read/dev.ana.integrate.in-measure.running-block");
  const plates = page.locator(".plate", { has: page.locator(".knobs") });
  await expect(plates.nth(0).locator("b")).toHaveText(["yes", "yes", "yes"]);
  await plates.nth(0).getByRole("button", { name: "1/n", exact: true }).nth(1).click();
  await expect(plates.nth(0).locator("b")).toHaveText(["no", "yes", "yes"]);
  await plates.nth(0).getByRole("button", { name: "n", exact: true }).nth(0).click();
  await expect(plates.nth(0).locator("b")).toHaveText(["no", "no", "yes"]);
  await expect(plates.nth(1)).toContainText("the caps are the only reason");
});

test("a smaller corner of the same shape leaves the volume as it was", async ({ page }) => {
  await open(page, "/read/dev.ana.measure.fubini.two-ways-to-slice");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The corner of the rectangle" }) });
  await expect(plate.locator(".big")).toHaveText("The rest has the volume −0.322.");
  await plate.getByRole("button", { name: "Halve the width and the height" }).click();
  await expect(plate.locator(".big")).toHaveText("The rest has the volume −0.322.");
  await plate.getByRole("slider").press("ArrowUp");
  await expect(plate.locator(".big")).not.toHaveText("The rest has the volume −0.322.");
});

test("the hills in the shade are the way of the hiker further down", async ({ page }) => {
  await open(page, "/read/dev.ana.lebesgue.absolutely-continuous.climb-without-slope");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "The height at 0" }) });
  await expect(plates.nth(1)).toContainText("Up 10, down 9.");
  await plates.nth(0).getByRole("button", { name: "always down" }).click();
  await expect(plates.nth(0)).toContainText("No point lies in the shade.");
  await expect(plates.nth(1)).toContainText("Up 0, down 8.");
});

test("the light is turned, and the shadow closes", async ({ page }) => {
  await open(page, "/read/dev.ana.fractals.projections.dust-in-the-light");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Turn the line" }) });
  await expect(plate.locator(".big")).toHaveText("The shadow has 2 pieces.");
  for (let i = 0; i < 7; i++) await plate.getByRole("slider", { name: "Turn the line" }).press("ArrowRight");
  await expect(plate.locator(".big")).toHaveText("The shadow has no gap.");
});

test("the throws, the glass, the powers, the field and the copies answer", async ({ page }) => {
  const at = async (id: string, button: string, said: string) => {
    await open(page, `/read/${id}`);
    const plate = page.locator(".plate", { has: page.getByRole("button", { name: button, exact: true }) });
    await plate.getByRole("button", { name: button, exact: true }).click();
    await expect(plate).toContainText(said);
  };
  await at("dev.ana.measure.radon-nikodym.which-coin", "Throw 10 times", "heads in 20 throws");
  await at("dev.ana.lebesgue.differentiation.grain-under-the-glass", "always the middle third", "Dust fills 0 of the picture.");
  await at("dev.ana.measure.egorov.stay-dry", "a block over [n, n + 1]", "The late points have infinite length.");
  await at("dev.ana.lebesgue.change-of-variables.crowded-field", "the root of s", "An even field.");
  await at("dev.ana.fractals.measure.two-copies", "copies that overlap", "This is not the dimension.");
});
