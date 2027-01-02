import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const slide = async (page: Page, name: string, key: string, times: number, nth = 0) => {
  await page.getByRole("slider", { name, exact: true }).nth(nth).focus();
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
};
const plates = (page: Page) => page.locator(".plate");

test("best sums: a wave that is missing changes nothing, a wrong part costs, and a constant has no arrows", async ({ page }) => {
  await open(page, "/read/dev.ana.fourier.bessel.the-constant-stays");
  const [best, start] = [plates(page).nth(0), plates(page).nth(1)];
  await slide(page, "Part of the newest share", "ArrowRight", 2);
  await expect(best).toContainText("With 80 % it would be the same.");
  await best.getByRole("button", { name: "up as down" }).click();
  await slide(page, "Waves up to", "ArrowRight", 1);
  await expect(best).toContainText("Your function has nothing of the waves with n = 2 and n = −2.");
  await best.getByRole("button", { name: "a constant" }).click();
  await expect(start).toContainText("There is no arrow that could turn.");
});

test("a drawn function: averages, jumps, heat, the far half, and the saw", async ({ page }) => {
  await open(page, "/read/dev.ana.fourier.unique.invisible-to-powers");
  await expect(plates(page)).toContainText("The partial sum leaves the strip");
  await plates(page).getByRole("button", { name: "a constant" }).click();
  await expect(plates(page)).toContainText("The partial sum is the constant itself.");

  await open(page, "/read/dev.ana.fourier.smooth.same-waves-moved");
  await plates(page).getByRole("button", { name: "a corner" }).click();
  await expect(plates(page)).toContainText("No jump. The upper row tends to 0.");
  await slide(page, "Height at 12 twelfths", "ArrowDown", 2);
  await expect(plates(page)).toContainText("A jump by 0.2.");

  await open(page, "/read/dev.ana.fourier.heat.fine-pattern-gone");
  await slide(page, "Crests of the wave with the error", "ArrowRight", 4);
  await expect(plates(page).nth(1)).toContainText("is off by more than 0.5");
  await slide(page, "What is left of the first wave", "ArrowRight", 13);
  await expect(plates(page).nth(0)).toContainText("This is the beginning.");

  await open(page, "/read/dev.ana.fourier.pointwise.far-half-changed");
  await plates(page).getByRole("button", { name: "nothing" }).click();
  await expect(plates(page)).toContainText("There is nothing on the far half now.");

  await open(page, "/read/dev.ana.fourier.gibbs.getting-worse");
  await expect(plates(page).nth(0)).toContainText("The highest value is 0.504");
  await expect(plates(page).nth(1)).toContainText("It cannot come above 0.5.");
});

test("a closed way: the prices, the turns and the regions, also through 0", async ({ page }) => {
  await open(page, "/read/dev.ana.complex.goursat.round-trip");
  await plates(page).getByRole("button", { name: "a figure of eight" }).click();
  await expect(plates(page)).toContainText("The area with signs is 0 here");
  await expect(plates(page)).toContainText("The hole costs one full turn.");

  await open(page, "/read/dev.ana.complex.winding.never-a-half");
  await expect(plates(page).nth(0)).toContainText("+1 +1 gives 2");
  await expect(plates(page).nth(1)).toContainText("the wire goes 0 times");
  await plates(page).nth(0).getByRole("button", { name: "beside it" }).click();
  await slide(page, "Corner 4", "ArrowLeft", 2);
  await slide(page, "Corner 5", "ArrowLeft", 2);
  await expect(plates(page).nth(0)).toContainText("The wire runs through 0.");
});

test("zeros and the leash, the way back, pins, corners and the way into a hole", async ({ page }) => {
  await open(page, "/read/dev.ana.complex.argument.dog-on-a-leash");
  await expect(plates(page).nth(0)).toContainText("3 zeros inside, and f(z) goes 3 times round 0.");
  await expect(plates(page).nth(1)).toContainText("The leash is short enough");
  await slide(page, "Radius of the disc", "ArrowRight", 10);
  await expect(plates(page).nth(0)).toContainText("All zeros are inside.");

  await open(page, "/read/dev.ana.complex.residue-paths.beside-the-line");
  await slide(page, "R", "ArrowLeft", 4);
  await expect(plates(page)).toContainText("Now the way runs through a pole.");
  await slide(page, "R", "ArrowLeft", 1);
  await expect(plates(page)).toContainText("line and way back cancel");

  await open(page, "/read/dev.ana.complex.open-mapping.pins-on-a-table");
  await plates(page).getByRole("button", { name: "Divide the edge evenly" }).click();
  await expect(plates(page)).toContainText("The largest product on the edge is 2.000.");
  await slide(page, "Pin 1", "ArrowUp", 3);
  await expect(page.getByRole("slider", { name: "Pin 1" })).toHaveAttribute("aria-valuetext", "10 degrees");
  await expect(plates(page)).not.toContainText("The largest product on the edge is 2.000.");

  await open(page, "/read/dev.ana.complex.cauchy-formula.four-points");
  await slide(page, "Exponent", "ArrowRight", 2);
  await expect(plates(page)).toContainText("So they give the value of z0.");
  await expect(plates(page)).toContainText("The corners are wrong.");
  await slide(page, "Exponent", "ArrowRight", 1);
  await slide(page, "The point z", "ArrowLeft", 12);
  await slide(page, "The point z", "ArrowDown", 10);
  await expect(plates(page)).toContainText("Right here, because both powers are 0 at 0.");
  await slide(page, "The point z", "ArrowRight", 1);
  await slide(page, "Exponent", "ArrowRight", 2);
  await expect(plates(page)).toContainText("Wrong, but by too little to show");

  await open(page, "/read/dev.ana.complex.removable.mended-by-a-square");
  await slide(page, "Direction in degrees", "ArrowRight", 6);
  await expect(plates(page)).toContainText("round the unit circle for ever");
});

test("curves, the cut, the balance, running intervals and bells", async ({ page }) => {
  await open(page, "/read/dev.ana.fourier.isoperimetric.always-improve");
  await plates(page).getByRole("button", { name: "twice round" }).click();
  await expect(plates(page)).toContainText("4πA is 50 % of L².");
  await slide(page, "Radius for n = 2", "ArrowLeft", 7);
  await expect(plates(page)).toContainText("The point stands still.");
  for (const [n, times] of [["1", 3], ["2", 6], ["-1", 9]] as const) await slide(page, `Radius for n = ${n}`, "ArrowRight", times);
  await expect(plates(page)).toContainText("The areas with their signs cancel.");
  await slide(page, "Radius for n = -1", "ArrowLeft", 9);
  await slide(page, "Radius for n = 2", "ArrowLeft", 5);
  await slide(page, "Radius for n = 1", "ArrowRight", 7);
  await expect(plates(page)).toContainText("just below 100 %");
  await slide(page, "Radius for n = 1", "ArrowLeft", 10);
  await slide(page, "Radius for n = 2", "ArrowLeft", 1);
  await slide(page, "Radius for n = -1", "ArrowRight", 10);
  await expect(plates(page)).toContainText("4πA is −100 % of L².");
  await slide(page, "Radius for n = -2", "ArrowRight", 1);
  await expect(plates(page)).toContainText("just above −100 %");

  await open(page, "/read/dev.ana.fourier.divergence.half-of-a-small-sum");
  await plates(page).getByRole("button", { name: "Q with n = 400" }).click();
  await slide(page, "N", "ArrowLeft", 10);
  await expect(plates(page)).toContainText("Now this is more than 2π");

  await open(page, "/read/dev.ana.fourier.lacunary.weighing-with-powers-of-three");
  await plates(page).getByRole("button", { name: "1, 2, 4, 8" }).click();
  await expect(plates(page)).toContainText("ways.");

  await open(page, "/read/dev.ana.fourier.carleson.running-intervals");
  await expect(plates(page)).toContainText("Hit 5 times");

  await open(page, "/read/dev.ana.transform.inversion.four-times-back");
  await plates(page).getByRole("button", { name: "TTTTf" }).click();
  await expect(plates(page)).toContainText("Your function is back.");

  await open(page, "/read/dev.ana.transform.poisson.almost-ten");
  await slide(page, "Width of the bell", "ArrowRight", 24);
  await expect(plates(page)).toContainText("The sum of the values is 3.000000.");
  await expect(page.getByRole("slider", { name: "Width of the bell" })).toHaveAttribute("aria-valuetext", "3.0");
});
