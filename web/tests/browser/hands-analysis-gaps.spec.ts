import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, slider: Locator, key: string, times: number) => {
  await slider.focus();
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
};
/** Pulls something by so many pixels, as a mouse or a pen does it. */
const pull = async (page: Page, what: Locator, dx: number, dy: number) => {
  await what.scrollIntoViewIfNeeded();
  const b = (await what.boundingBox())!;
  const [x, y] = [b.x + b.width / 2, b.y + b.height / 2];
  await page.mouse.move(x, y);
  await page.mouse.down();
  await page.mouse.move(x + dx, y + dy, { steps: 5 });
  await page.mouse.up();
};

test("the prices of five months belong to the beads and to the ladder of means", async ({ page }) => {
  await open(page, "/read/dev.ana.ineq.jensen.same-money-every-month");
  const beads = page.locator(".plate", { has: page.getByRole("group", { name: "Prices to begin with" }) });
  const ladder = page.locator(".plate", { hasText: "The exponent is" });
  await beads.getByRole("button", { name: "always the same" }).click();
  await expect(beads.locator(".big")).toHaveText("Both pay 12 for a kilogram.");
  await expect(ladder).toContainText("All five prices are equal");
  await press(page, beads.getByRole("slider", { name: "The price in month 1" }), "ArrowRight", 5);
  await expect(beads.locator(".big")).toContainText("Anna pays 13 for a kilogram, and Ben 12.75.");
  await press(page, ladder.getByRole("slider", { name: "The exponent of the mean" }), "ArrowRight", 4);
  await expect(ladder.locator(".big")).toHaveText("The mean is 13.");
  await expect(ladder).toContainText("the price that Anna pays");
});

test("the receipt is sorted by swaps, and the best partner is found on the curve", async ({ page }) => {
  await open(page, "/read/dev.ana.ineq.rearrangement.wet-receipt");
  const receipt = page.locator(".plate", { has: page.getByRole("group", { name: "Receipts" }) });
  const line = (price: string) => receipt.getByRole("button", { name: `The line with the price ${price} ` });
  await expect(receipt.locator(".big")).toHaveText("The bill is 59.");
  await line("2").click();
  await line("3").click();
  await expect(receipt).toContainText("3 higher");
  await line("5").press("Enter");
  await line("9").press("Enter");
  await expect(receipt.locator(".big")).toHaveText("The bill is 78.");
  await line("3").click();
  await line("5").click();
  await expect(receipt.locator(".big")).toHaveText("The bill is 82.");
  await expect(receipt).toContainText("No pairing gives a higher bill.");
  const partner = page.locator(".plate", { has: page.getByRole("group", { name: "The list a" }) });
  await partner.getByRole("button", { name: "a = (2, 2)" }).click();
  await expect(partner).toContainText("there the partners are better");
  await press(page, partner.getByRole("slider", { name: "The partner b" }), "ArrowDown", 70);
  await expect(partner).toContainText("The best partner is here, or very near.");
});

test("rain on eight days never brings four times as much", async ({ page }) => {
  await open(page, "/read/dev.ana.inequalities-two.hardy-series.one-day-of-rain");
  const rain = page.locator(".plate", { has: page.getByRole("group", { name: "Rain to begin with" }) });
  await expect(rain.locator(".big")).toHaveText("That is about 1.64 times as much.");
  await press(page, rain.getByRole("slider", { name: "The rain of day 1" }), "ArrowDown", 20);
  await expect(rain.locator(".big")).toHaveText("No rain, and all averages are 0.");
  await pull(page, rain.getByRole("slider", { name: "The rain of day 3" }), 0, -60);
  await expect(rain.locator(".big")).toContainText("times as much");
});

test("a polygon, three masks and a transfer", async ({ page }) => {
  await open(page, "/read/dev.ana.ineq.jensen.one-face-many-masks");
  const polygon = page.locator(".plate", { has: page.getByRole("group", { name: "Corners to begin with" }) });
  await polygon.getByRole("button", { name: "all in one half" }).click();
  await expect(polygon).toContainText("Even this bead is below the line.");
  await polygon.getByRole("button", { name: "regular" }).click();
  await expect(polygon.locator(".big")).toHaveText("The area is about 2.74.");
  await press(page, polygon.getByRole("slider", { name: "Corner 2" }), "ArrowRight", 3);
  await expect(polygon).toContainText("The regular polygon with 7 corners has about 2.74.");
  const masks = page.locator(".plate", { has: page.getByRole("group", { name: "The mask" }) });
  await expect(masks.locator(".big")).toHaveText("The product is 105. With the same sum it could be 256.");
  await masks.getByRole("button", { name: "two lists" }).click();
  await press(page, masks.getByRole("slider", { name: /^Bead 1/ }), "ArrowRight", 7);
  await press(page, masks.getByRole("slider", { name: /^Bead 2/ }), "ArrowRight", 2);
  await expect(masks).toContainText("All beads are at one place, and both sides are equal.");
  const coins = page.locator(".plate", { hasText: "The largest ones together have" });
  await coins.getByRole("button", { name: "Person 1," }).click();
  await coins.getByRole("button", { name: "Person 5," }).click();
  await expect(coins).toContainText("have 8, 12, 15, 18, 20.");
});

test("limits of functions: the tools come alive and answer", async ({ page }) => {
  for (const [id, count] of [["dev.ana.contract.sup-norm.right-for-every-weight", 2], ["dev.ana.integral.weierstrass.only-plus-and-times", 2]] as const) {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(e.message));
    await open(page, `/read/${id}`);
    const plates = page.locator(".plate", { has: page.locator("svg.art") });
    await expect(plates).toHaveCount(count);
    for (let i = 0; i < count; i++) {
      const slider = plates.nth(i).getByRole("slider").first();
      const before = await plates.nth(i).locator("svg.art").first().innerHTML();
      await press(page, slider, "ArrowRight", 3);
      await expect.poll(() => plates.nth(i).locator("svg.art").first().innerHTML()).not.toBe(before);
    }
    expect(errors).toEqual([]);
  }
});

test("the best line is found by hand, the errors are levelled, and a tolerance asks for a degree", async ({ page }) => {
  await open(page, "/read/dev.ana.approx.equioscillation.room-for-one-line");
  const line = page.locator(".plate", { has: page.getByRole("slider", { name: "The height of the line at 0" }) });
  await expect(line.locator(".big")).toHaveText("The greatest error is 0.25.");
  await press(page, line.getByRole("slider", { name: "The height of the line at 0" }), "ArrowUp", 5);
  await press(page, line.getByRole("slider", { name: "The height of the line at 1" }), "ArrowUp", 5);
  await expect(line.locator(".big")).toHaveText("The greatest error is 0.125.");
  await expect(line).toContainText("It is reached at three places.");
  const level = page.locator(".plate", { has: page.getByRole("group", { name: "The greatest degree" }) });
  await expect(level.locator(".big")).toHaveText("The best error lies between about 0.1035 and about 0.1465.");
  await level.getByRole("button", { name: "Move the points to the tops" }).click();
  await expect(level.locator(".big")).toHaveText("The best error is about 0.1250.");
  const degree = page.locator(".plate", { hasText: "The error may be at most" });
  await expect(degree.locator(".big")).toHaveText("Degree 28 is enough, and degree 27 is not.");
  await degree.getByRole("button", { name: "eˣ, smooth" }).click();
  await expect(degree.locator(".big")).toHaveText("Degree 3 is enough, and degree 2 is not.");
});
