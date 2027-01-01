import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("a kilometre nobody ran: the reader's run is met again with a rest", async ({ page }) => {
  await open(page, "/read/dev.ana.cont.universal-chord.kilometre-nobody-ran");
  const run = plate(page, "Where the window begins").first();
  const rest = plate(page, "Place of the lamp post");
  await expect(run).toContainText("The kilometre that begins at about 0.64 takes exactly the average time.");
  await run.getByRole("button", { name: "the other day" }).click();
  await expect(run).toContainText("Every kilometre is faster than the average.");
  await run.getByRole("button", { name: "faster and faster" }).click();
  await expect(run).toContainText("One of them is the average at once.");
  await expect(rest).toContainText("average");
  await pull(rest, "Length of the rest, in seconds", "ArrowLeft", 2);
  await expect(rest).toContainText("The kilometre that begins at 1.00 takes exactly the average time.");
});

test("the fastest kilometre: a condition is taken away, and one tolerance is named", async ({ page }) => {
  await open(page, "/read/dev.ana.cont.extreme.fastest-kilometre");
  const own = plate(page, "Original height 1");
  await expect(own).toContainText("The largest value is 0.90, at 1.00.");
  await own.getByRole("button", { name: "The right end belongs to it" }).click();
  await expect(own).toContainText("run to the missing right end");
  await pull(own, "Original height 5", "ArrowLeft", 7);
  await expect(own).toContainText("The largest value is 0.60, at 0.75.");
  const delta = plate(page, "Your δ");
  await delta.getByRole("button", { name: "√x on [0, 1]" }).click();
  await expect(delta).toContainText("Your δ is good for all points.");
  await delta.getByRole("button", { name: "1/x on (0, 1]" }).click();
  await pull(delta, "Your δ", "ArrowLeft", 18);
  await expect(delta).toContainText("For every δ there are such points.");
  await delta.getByRole("button", { name: "x² on the whole line" }).click();
  await delta.getByRole("button", { name: "ε = 1", exact: true }).click();
  await pull(delta, "Your δ", "ArrowRight", 12);
  await expect(delta).toContainText("Take 128 and √16385, which is about 128.00391.");
});

test("first arrivals: rests at lamp posts, and a pair that becomes level", async ({ page }) => {
  await open(page, "/read/dev.ana.cont.injective-monotone.first-arrivals");
  const two = plate(page, "The moment");
  await expect(two).toContainText("The arrival jumps at one place");
  await two.getByRole("button", { name: "Rest at 1.00 kilometres" }).click();
  await expect(two).toContainText("Neither story jumps.");
  await two.getByRole("button", { name: "Rest at 2.00 kilometres" }).press("Enter");
  await expect(two).toContainText("The rest at the finish makes no jump");
  const pair = plate(page, "Value 1");
  await pair.getByRole("button", { name: /Go to the level pair/ }).click();
  await expect(pair).toContainText("Here both have the same value.");
  await expect(pair).toContainText("At about 0.42 and at about 0.67 the function has the same value, about 0.76.");
  // Very near is not level: the slider at 0.85, and the pair is level at 11/13.
  await pair.getByRole("slider", { name: "the pair walks" }).fill("0.85");
  await expect(pair).toContainText("goes down");
  await expect(pair).not.toContainText("Here both have the same value.");
  await pair.getByRole("button", { name: "up and up" }).click();
  await expect(pair).toContainText("every pair goes up");
});

test("marks everywhere: a smaller window, and a price of the reader's own", async ({ page }) => {
  await open(page, "/read/dev.ana.cont.continuous-at-irrationals.marks-everywhere");
  const closer = plate(page, "How often the window has been halved");
  await expect(closer).toContainText("The spread in this window is 1.");
  await pull(closer, "How often the window has been halved", "ArrowRight", 9);
  await expect(closer).toContainText("The spread in this window is 1⁄29.");
  await closer.getByRole("button", { name: "a fraction" }).click();
  await expect(closer).toContainText("the spread never sinks below 1⁄5.");
  const shop = plate(page, "The amount and the price that you want");
  await expect(shop).toContainText("You want the amount 1.5 for the price −1.2.");
  await pull(shop, "The amount and the price that you want", "ArrowUp");
  await expect(shop).toContainText("for the price −1.1.");
});

test("the missing border: a sheet is cut, and no fraction is the border", async ({ page }) => {
  await open(page, "/read/dev.ana.line.supremum.the-missing-border");
  const sheet = plate(page, "Long side");
  await expect(sheet).toContainText("297² − 2 · 210² = 9");
  for (let i = 0; i < 5; i++) await sheet.getByRole("button", { name: "Cut two squares off" }).click();
  await expect(sheet).toContainText("Here the cutting ends: after one square nothing is left.");
  await expect(sheet.getByRole("button", { name: "Cut two squares off" })).toBeDisabled();
  const border = plate(page, "Numerator");
  await expect(border).toContainText("Yours is an upper bound, but not the least.");
  await pull(border, "Numerator", "ArrowLeft", 3);
  await expect(border).toContainText("Yours is not an upper bound.");
  await border.getByRole("button", { name: /Then I name yours/ }).click();
  await expect(border).toContainText("You have taken my fraction once");
});

test("six promises: halves with and without end, and umbrellas", async ({ page }) => {
  await open(page, "/read/dev.ana.line.equivalent-forms.six-promises");
  const halves = page.locator(".plate", { has: page.getByRole("button", { name: "Keep the left half" }) });
  await halves.getByRole("button", { name: "1, ½, ⅓, …" }).click();
  await halves.getByRole("button", { name: "Keep the right half" }).click();
  await expect(halves).toContainText("This half contains only 2 terms.");
  await halves.getByRole("button", { name: "One step back" }).click();
  await expect(halves).toContainText("From 0 to 1 there are infinitely many terms.");
  const roofs = plate(page, "Left end of interval 1");
  await expect(roofs).toContainText("Nobody covers 0.35.");
  await pull(roofs, "Right end of interval 1", "ArrowRight");
  await expect(roofs).toContainText("Everything from 0 to 1 is dry.");
  for (let i = 0; i < 3; i++) await roofs.getByRole("button", { name: "Take the last one away" }).click();
  await expect(page.locator(".plate", { hasText: "There is no interval at all." })).toContainText("Nobody covers 0.00.");
});
