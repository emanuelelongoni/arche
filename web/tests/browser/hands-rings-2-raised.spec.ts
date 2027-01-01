import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("four zeros are joined in another way, and the line of two of them is not prime", async ({ page }) => {
  await open(page, "/read/dev.ring.circle.degree.three-ways");
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "Point 4" }) });
  await expect(plates).toHaveCount(2);
  await plates.nth(0).getByRole("button", { name: "1 with 2, 3 with 4" }).click();
  await expect(plates.nth(0)).toContainText("the zeros 0° and 90°, and the zeros 180° and 270°");
  await expect(plates.nth(1)).toContainText("Here the function of points 1 and 2 is itself one of the factors.");
  await plates.nth(1).getByRole("button", { name: "1 with 4, 2 with 3" }).click();
  await expect(plates.nth(1)).toContainText("So it is not prime.");
  await plates.nth(0).getByRole("slider", { name: "Point 2" }).focus();
  for (let i = 0; i < 6; i++) await page.keyboard.press("ArrowLeft");
  await expect(plates.nth(0)).toContainText("Here only two of the three ways are different.");
  await expect(plates.nth(1)).toContainText("It is 0 twice at 0°.");
});

test("common zeros decide whether there is a greatest common divisor", async ({ page }) => {
  await open(page, "/read/dev.ring.circle.gcd.odd-number");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Zero 4 of g" }) });
  await expect(plate).toContainText("90° and 180°, or 0° and 180°, or 0° and 90°.");
  await plate.getByRole("button", { name: "one place in common" }).click();
  await expect(plate).toContainText("None is left, and 1 is a greatest common divisor.");
});

test("two ideals, their product and their sum", async ({ page }) => {
  await open(page, "/read/dev.ring.circle.ideals.three-points");
  const plates = page.locator(".plate", { has: page.locator(".rings") });
  await expect(plates.nth(1)).toContainText("Neither I nor J has one generator, and their product has one.");
  await plates.nth(0).getByRole("button", { name: "J: 0°, now once" }).press("Enter");
  await plates.nth(0).getByRole("button", { name: "J: 0°, now twice" }).press("Enter");
  await expect(plates.nth(0)).toContainText("I + J is the whole ring.");
  await expect(plates.nth(1)).toContainText("J has one generator, and I and the product have none.");
});

test("the circle without a point is a line, and a double quotient lies in a disc", async ({ page }) => {
  await open(page, "/read/dev.ring.circle.cut.one-point-removed");
  const cut = page.locator(".plate", { has: page.getByRole("slider", { name: "The point of the circle" }) });
  await cut.getByRole("slider", { name: "The image on the line" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowRight");
  await expect(cut).toContainText("cos t − 2 · (1 − sin t)");
  await cut.getByRole("button", { name: "q itself" }).click();
  await expect(cut).toContainText("has no image");
  const disc = page.locator(".plate", { has: page.getByRole("slider", { name: "The quotient z" }) });
  await expect(disc).toContainText("If α and β lie in an ideal, so does 2β − γα, and it is smaller than α. Here it is not 0.");
  await expect(disc).not.toContainText("2β = γα");
  await disc.getByRole("button", { name: "farthest away" }).click();
  await expect(disc).toContainText("Here it is 0: 2β = γα.");
  await disc.getByRole("button", { name: "in a disc" }).click();
  await expect(disc).toContainText("z lies in a disc.");
});

test("another height on the sphere and on the circle", async ({ page }) => {
  await open(page, "/read/dev.ring.circle.sphere.one-minus-height");
  const plate = page.locator(".plate", { has: page.locator(".heights") });
  await expect(plate.locator("td")).toHaveText(["prime", "not prime", "not prime", "not prime"]);
  await plate.getByRole("slider", { name: "Height of the plane" }).press("ArrowUp");
  await expect(plate.locator("td")).toHaveText(["prime", "prime", "prime", "not prime"]);
});

test("numbers with the root of 2, a prime in a product, and strings of beads", async ({ page }) => {
  await open(page, "/read/dev.ring.factors.associates.forgetting-units");
  const two = page.locator(".plate", { has: page.getByRole("button", { name: "y times 1 + √2" }) });
  await two.nth(0).getByRole("button", { name: "y times 1 + √2" }).click();
  await expect(two.nth(0)).toContainText("11 + 8√2 = (3 − √2) · (7 + 5√2)");
  await two.nth(0).getByRole("button", { name: "the two factors of 7" }).click();
  await expect(two.nth(1)).toContainText("Neither ideal lies in the other.");
  await open(page, "/read/dev.ring.factors.pid-unique.two-halves");
  const one = page.locator(".plate", { has: page.getByRole("slider", { name: "a", exact: true }) });
  await one.getByRole("button", { name: "6, 4 and 3" }).click();
  await expect(one).toContainText("6 divides 12 = 4 · 3 and neither factor.");
  await open(page, "/read/dev.ring.factors.carlitz.black-beads");
  const string = page.locator(".plate", { has: page.locator(".beads") });
  await expect(string).toContainText("One factorisation has 2 factors, and another one has 4.");
  await string.getByRole("button", { name: "two colours" }).click();
  await expect(string).toContainText("Every factorisation has 3 factors.");
  await string.getByRole("button", { name: "one more c" }).click();
  await expect(string).toContainText("This string belongs to no element.");
});
