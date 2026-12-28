import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.prob.${id}`;

test("stones are moved by a press, and the plan goes on to the shortest lists", async ({ page }) => {
  await open(page, read("line.gauss-markov.two-stones"));
  const plates = page.locator(".plate", { has: page.locator(".pb-stone") });
  await expect(plates).toHaveCount(2);
  await expect(plates.nth(0)).toContainText("The second stone has two errors to bear");
  // The first stone of the second weighing goes to the right pan, then beside the balance.
  const stone = plates.nth(0).getByRole("button", { name: /^Weighing 2, first stone/ });
  await stone.click();
  await stone.focus();
  await page.keyboard.press("Enter");
  await expect(stone).toHaveAttribute("aria-label", "Weighing 2, first stone: not used");
  await expect(plates.nth(0)).toContainText("Each is as sure as with one stone at a time.");
  await plates.nth(0).getByRole("button", { name: "always together" }).click();
  await expect(plates.nth(0)).toContainText("Neither weight can be found.");
  await expect(plates.nth(1)).toContainText("No list is unbiased.");
  await plates.nth(1).getByRole("button", { name: "sum and difference" }).click();
  await plates.nth(1).getByRole("slider", { name: "Steps away from the shortest list" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plates.nth(1)).toContainText("It is still unbiased");
});

test("the five heights are the same in three parts", async ({ page }) => {
  await open(page, read("line.nested.five-points"));
  const plates = page.locator(".plate", { has: page.getByRole("slider", { name: "Height above 0" }) });
  await expect(plates).toHaveCount(3);
  await expect(plates.nth(1)).toContainText("F ≈ 6.40 : 1.20 ≈ 5.33");
  await expect(plates.nth(2)).toContainText("16 of the 120 orders");
  await plates.nth(0).getByRole("button", { name: "degree 4" }).click();
  await expect(plates.nth(0)).toContainText("Above 3 it says −24.0.");
  await expect(plates.nth(1)).toContainText("Nothing is left to judge it by.");
  await plates.nth(0).getByRole("button", { name: "all equal" }).click();
  await plates.nth(0).getByRole("slider", { name: "Height above 2" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(plates.nth(2)).toContainText("With normal errors the t law gives");
});

test("a point is pulled by hand, and the interval follows", async ({ page }) => {
  await open(page, read("line.residual.three-angles"));
  const point = page.getByRole("slider", { name: "Height above 2" });
  await point.scrollIntoViewIfNeeded();
  const box = (await point.boundingBox())!;
  await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2);
  await page.mouse.down();
  await page.mouse.move(box.x + box.width / 2, box.y + box.height / 2 + 2000, { steps: 4 });
  await page.mouse.up();
  await expect(point).toHaveAttribute("aria-valuenow", "0");
  await expect(page.locator(".plate", { has: point })).toContainText("0.00 ± ");
});

test("draws from the reader's own box are counted", async ({ page }) => {
  await open(page, read("evidence.duality.behind-a-curtain"));
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Tickets in the box" }) });
  await expect(plate).toContainText("Your 40 is not in it.");
  await plate.getByRole("button", { name: "A hundred draws" }).click();
  await expect(plate).toContainText("100 draws so far");
  await plate.getByRole("slider", { name: "Tickets in the box" }).focus();
  for (let i = 0; i < 40; i++) await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("rejected by no ticket at all");
  await plate.getByRole("button", { name: "A hundred draws" }).click();
  await expect(plate).toContainText("all lists contained 4");
});

test("the purse, and a coin that is looked at again and again", async ({ page }) => {
  await open(page, read("evidence.p-value.seven-in-a-thousand"));
  const shop = page.locator(".plate", { has: page.locator(".pb-shop") });
  for (const name of [/^a/, /^e/]) await shop.locator(".pb-shop").getByRole("button", { name }).click();
  await expect(shop).toContainText("Without a coin, no test of the size 5 or less has more power.");
  for (const name of [/^a/, /^b/]) await shop.locator(".pb-shop").getByRole("button", { name }).click();
  await expect(shop).toContainText("You frighten nobody, and you find nobody.");
  const looks = page.locator(".plate", { has: page.getByRole("button", { name: "Up to 3000" }) });
  await expect(looks).toContainText("59 heads in 100 tosses: p-value 0.089, fortune 4.99.");
  await looks.getByRole("button", { name: "Up to 3000" }).click();
  await expect(looks).toContainText("in 3000 tosses");
  await expect(looks.getByRole("button", { name: "A hundred tosses" })).toBeDisabled();
});

test("a hill with and without a top", async ({ page }) => {
  await open(page, read("families.derivatives.slope-is-the-mean"));
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Go to the top" }) });
  await plate.getByRole("button", { name: "Go to the top" }).click();
  await expect(plate).toContainText("This is the top: the two agree.");
  await plate.getByRole("slider", { name: /heads in ten tosses/ }).focus();
  for (let i = 0; i < 3; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The hill rises to the right for ever.");
  await expect(plate.getByRole("button", { name: "Go to the top" })).toBeDisabled();
});

test("a pupil is moved to the other answer, and a study loses a cell", async ({ page }) => {
  await open(page, read("families.logistic.no-best-curve"));
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Pupil 2" }) });
  await plate.getByRole("slider", { name: "Pupil 2" }).focus();
  await page.keyboard.press("ArrowDown");
  await expect(plate).toContainText("All with more than 3.5 hours passed");
  await open(page, read("families.two-classes.half-are-ill"));
  const study = page.locator(".plate", { has: page.locator(".pb-table") });
  await expect(study).toContainText("is about 1.17, and not 3.5.");
  await study.getByRole("button", { name: "two errors that cancel" }).click();
  await expect(study).toContainText("is 3.50, as in the country.");
});

test("a printer that cannot have made the box, and a rule that goes on", async ({ page }) => {
  await open(page, read("statistics.bayes.weighed-boxes"));
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Largest box" }) });
  await plate.getByRole("slider", { name: "Largest ticket" }).focus();
  for (let i = 0; i < 50; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("The box holds 80 tickets.");
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("This cannot happen.");
  await open(page, read("statistics.rao-blackwell.largest-ticket"));
  const rules = page.locator(".plate", { has: page.getByRole("slider", { name: "Factor of the average" }) });
  await rules.nth(0).getByRole("button", { name: "twice the average, minus 1" }).click();
  await expect(rules.nth(0)).toContainText("Mean squared error 123, and averaged 61.5.");
  await expect(rules.nth(1)).toContainText("yours is the unbiased rule itself");
});

test("more observations, a duel between equal coins, and three numbers", async ({ page }) => {
  await open(page, read("statistics.glivenko.staircase"));
  const stairs = page.locator(".plate", { has: page.getByRole("button", { name: "Ten more" }) });
  await stairs.getByRole("button", { name: "Ten more" }).click();
  await expect(stairs).toContainText("20 observations");
  await expect(stairs).toContainText("Before it was 0.240.");
  const duel = page.locator(".plate", { has: page.getByRole("slider", { name: "Number of tosses" }) });
  await duel.getByRole("slider", { name: "Chance of heads that the wrong law names" }).focus();
  for (let i = 0; i < 4; i++) await page.keyboard.press("ArrowLeft");
  await expect(duel).toContainText("There is no duel.");
  await open(page, read("statistics.stein-paradox.cat-bridge-book"));
  const three = page.locator(".plate", { has: page.getByRole("slider", { name: "The factor a" }) });
  await expect(three).toContainText("The total falls from 3 to about 2.87.");
  await three.getByRole("button", { name: "all at 0" }).click();
  await expect(three).toContainText("The total falls from 3 to 2.00.");
});
