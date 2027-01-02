import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const write = async (page: Page, at: ReturnType<Page["locator"]>, words: string) => {
  await at.getByRole("textbox").first().click();
  await page.keyboard.type(words);
};

test("help with a hard problem opens step by step, and the tool comes with the first", async ({ page }) => {
  await open(page, "/atom/x.nt.counting-squares.exactly-2027");
  const stuck = page.locator(".stuck");
  const first = stuck.getByRole("button", { name: "A question back" });
  await expect(first).toBeDisabled();
  await expect(stuck.locator(".centre__sheet")).toHaveCount(0);
  await write(page, stuck, "I counted around one crossing");
  await first.click();
  await expect(stuck).toContainText("5 crossings inside");
  await stuck.getByRole("slider", { name: "Centre of the circle" }).focus();
  for (let i = 0; i < 10; i++) await page.keyboard.press("ArrowRight");
  await expect(stuck).toContainText("6 crossings inside");
  await stuck.getByRole("button", { name: "A smaller question" }).click();
  await stuck.getByRole("button", { name: "The idea" }).click();
  await expect(stuck.locator(".practice__said")).toHaveCount(3);
  await expect(page.getByText("We guess that it takes")).toBeHidden();
  await page.getByText("Show a solution").click();
  await expect(page.getByText("We guess that it takes")).toBeVisible();
});

test("a first move is compared once something is written", async ({ page }) => {
  await open(page, "/practice/sums-squares");
  const moves = page.locator("#moves");
  await expect(moves.getByRole("button", { name: "Compare" })).toBeDisabled();
  await write(page, moves, "factorise");
  await moves.getByRole("button", { name: "Compare" }).click();
  await expect(moves).toContainText("Do not search.");
  await moves.getByRole("button", { name: "The next question" }).click();
  await expect(moves).toContainText("2 of 10");
  await expect(moves.getByRole("button", { name: "Compare" })).toBeDisabled();
});

test("a paper keeps what came in time apart from what came later", async ({ page }) => {
  await page.clock.install();
  await open(page, "/practice/sums-squares/paper");
  await page.getByRole("button", { name: "Begin, 90 minutes" }).click();
  await expect(page.getByRole("timer")).toHaveText("About 90 minutes left");
  const one = page.locator(".question").first();
  await write(page, one, "only 2029");
  await page.clock.runFor(1000);
  await expect(one.getByText("After the time")).toHaveCount(0);
  await page.reload();
  await expect(one).toContainText("only 2029");
  await page.clock.fastForward(91 * 60_000);
  await expect(page.getByText("The time is over.")).toBeVisible();
  await expect(one.locator("[inert]")).toHaveCount(1);
  await expect(one.getByText("After the time")).toBeVisible();
  await page.getByRole("button", { name: "I have finished" }).click();
  await one.getByRole("button", { name: "Nearly" }).click();
  await expect(page.getByText("Part one: 0 of 4 whole.")).toBeVisible();
  await expect(page.getByText("Worth another visit:")).toBeVisible();
});
