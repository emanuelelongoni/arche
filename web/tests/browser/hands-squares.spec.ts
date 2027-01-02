import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const at = async (page: Page, id: string) => {
  await open(page, `/read/dev.nt.squares.${id}`);
  return page.locator(".plate").first();
};

test("three steps lead down to 773", async ({ page }) => {
  const plate = await at(page, "descent.times-one-hundred-and-thirty");
  for (let i = 0; i < 3; i++) await plate.getByRole("button", { name: "Do the step" }).click();
  await expect(plate).toContainText("Done: 773 = 17² + 22².");
});

test("the primes that are 3 modulo 4 explain the empty numbers", async ({ page }) => {
  const plate = await at(page, "which.three-comes-twice");
  await plate.getByRole("button", { name: "5", exact: true }).click();
  await expect(plate).toContainText("Struck by mistake: 5, 10");
  await plate.getByRole("button", { name: "5", exact: true }).click();
  for (const q of [3, 7, 11, 19, 23, 31, 43, 47]) await plate.getByRole("button", { name: String(q), exact: true }).click();
  await expect(plate).toContainText("Every empty number is struck, and no filled one.");
});

test("the paper hits, and a built-in number helps", async ({ page }) => {
  const plate = await at(page, "next.fifteen-steps");
  const until = plate.getByRole("button", { name: "until the paper hits" });
  await until.click();
  await expect(plate).toContainText("Lost at 7: 4 = 2² + 0². The crossing 2 to the right and 0 above lies on the circle.");
  await plate.getByRole("button", { name: "7", exact: true }).click();
  await expect(plate).toContainText("Nothing is opened yet.");
  await plate.getByRole("button", { name: "to the next chance" }).click();
  await expect(plate).toContainText("At 3 the circle meets no crossing, for 111 is not a sum of two squares.");
  await until.click();
  await expect(plate).toContainText("Lost at 11: 113 = 8² + 7².");
  await expect(plate).toContainText("21 lost at 11, 3 lost at 7.");
});

test("twelve rows show what luck was, also for the reader's own diameter", async ({ page }) => {
  const game = await at(page, "next.fifteen-steps");
  const rows = page.locator(".plate").nth(1);
  await expect(rows).not.toContainText("3, 15, 23");
  await rows.getByRole("button", { name: "compare" }).click();
  await expect(rows).toContainText("In all 12 rows these chances pass: 3, 15, 23, 27, 39, 51.");
  await rows.getByRole("button", { name: "24 more rows" }).click();
  await expect(rows).toContainText("In all 36 rows these chances pass: 3, 15, 23, 27, 39, 51.");
  await game.getByRole("button", { name: "13", exact: true }).click();
  await game.getByRole("button", { name: "until the paper hits" }).click();
  await rows.getByRole("button", { name: "39, yours" }).click();
  await rows.getByRole("button", { name: "compare" }).click();
  await expect(rows).toContainText("these chances pass: 3, 15, 39, 51.");
  const columns = page.locator(".plate").nth(2);
  await columns.getByRole("button", { name: "39, yours" }).click();
  await game.getByRole("button", { name: "7", exact: true }).click();
  await game.getByRole("button", { name: "until the paper hits" }).click();
  for (const plate of [rows, columns]) {
    await expect(plate.getByRole("button", { name: "273, yours" })).toHaveAttribute("aria-pressed", "false");
    await expect(plate.getByRole("button", { name: "39", exact: true })).toHaveAttribute("aria-pressed", "true");
  }
});

test("the paper finds the last columns", async ({ page }) => {
  await at(page, "next.fifteen-steps");
  const plate = page.locator(".plate").nth(2);
  await plate.getByRole("slider", { name: "Column" }).focus();
  await page.keyboard.press("End");
  await expect(plate).toContainText("In the column 103 the first crossing outside has the height 11. There the paper hits at 71, after 17 chances.");
  await plate.getByRole("button", { name: "go there" }).click();
  await expect(plate).toContainText("hits at 63, after 15 chances.");
});

test("the switches reach new points of the circle", async ({ page }) => {
  const plate = await at(page, "ways.twenty-four-points");
  await expect(plate).toContainText("You have reached 1 of 24 points.");
  await plate.getByRole("group", { name: "Turn by the factor" }).getByRole("button", { name: "i", exact: true }).click();
  await expect(plate).toContainText("You have reached 2 of 24 points.");
});

test("the odd divisors count the crossings", async ({ page }) => {
  const plate = await at(page, "circle.three-hundred-and-sixteen");
  await expect(plate).toContainText("84 too many");
  await plate.getByRole("slider", { name: "Largest divisor" }).focus();
  for (let i = 0; i < 49; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("316, the number of crossings besides the centre.");
});

test("for a number that is not a prime the descent can stand still", async ({ page }) => {
  const plate = await at(page, "four.the-bad-case");
  await plate.getByRole("button", { name: "12, not a prime" }).click();
  await expect(plate).toContainText("So the new multiple is 4, as large as before.");
  await plate.getByRole("button", { name: "31", exact: true }).click();
  await plate.getByRole("button", { name: "Do the step" }).click();
  await expect(plate).toContainText("Done: 31 =");
});

test("a line leads to integers", async ({ page }) => {
  const plate = await at(page, "three.a-line-through-a-sphere");
  await plate.getByRole("button", { name: "Crossing (2, 0)" }).click();
  await expect(plate).toContainText("The second point is (1, −2).");
  await plate.getByRole("button", { name: "Go there" }).click();
  await expect(plate).toContainText("Both are integers: 5 = 1² + 2².");
});

test("a distance next to 0 or to 1 is shown exactly", async ({ page }) => {
  const plate = await at(page, "three.a-line-through-a-sphere");
  const walk = async (...crossings: string[]) => {
    for (const [i, c] of crossings.entries()) {
      if (i) await plate.getByRole("button", { name: "Go there" }).click();
      await plate.getByRole("button", { name: `Crossing (${c})`, exact: true }).click();
    }
  };
  await walk("-4, 0", "4, -4", "1, -2");
  await expect(plate).toContainText("is 4/10765, less than 1.");
  await plate.getByRole("button", { name: "x² + y² = 13" }).click();
  await walk("-3, 4", "-2, 0", "-3, -2");
  await expect(plate).toContainText("is 2548/2549, less than 1.");
});

test("partners are joined", async ({ page }) => {
  const plate = await at(page, "four-ways.eight-times");
  await plate.getByRole("button", { name: "2 1 1 5" }).click();
  await expect(plate).toContainText("the quotient is 1, the remainder 1");
  await plate.getByRole("button", { name: "1 2 1 3" }).click();
  await expect(plate).toContainText("Right:");
});

test("the middle is exactly 1 away in four dimensions", async ({ page }) => {
  const plate = await at(page, "halves.one-single-point");
  for (const [i, n, key] of [[1, 2, "ArrowRight"], [2, 1, "ArrowRight"], [3, 3, "ArrowRight"]] as const) {
    await plate.getByRole("slider", { name: `Coordinate ${i}` }).focus();
    for (let k = 0; k < n; k++) await page.keyboard.press(key);
  }
  await expect(plate).toContainText("This is exactly 1.");
  await plate.getByRole("button", { name: "Admit the middle" }).click();
  await expect(plate).toContainText("is 0.000 away");
});
