import { expect, test } from "@playwright/test";

test("a guide is found from a page of mathematics, and what is written in it leads back to it", async ({ page }) => {
  await page.goto("/atom/nt.primes.infinite");
  await page.getByRole("link", { name: "How to read a proof" }).click();
  await expect(page.getByRole("heading", { level: 1, name: "How to read a proof" })).toBeVisible();
  await page.getByRole("button", { name: "Yes", exact: true }).first().click();
  await expect(page.getByText("Try 12.")).toBeVisible();
  const line = page.locator("#line-1");
  await line.getByText("Write your answer").click();
  await line.locator(".cm-content").fill("It is a choice");
  await page.waitForTimeout(800);
  await page.goto("/desk");
  await expect(page.getByText("It is a choice")).toBeVisible();
  await page.locator(".solutions a").first().click();
  await expect(page).toHaveURL(/\/guide\/reading-a-proof/);
});

test("the table of runs marks what was tried, and changes with the step", async ({ page }) => {
  await page.goto("/guide/a-question-of-your-own");
  const [play, further, own] = [0, 1, 2].map((i) => page.locator(".runs").nth(i));
  await expect(play.locator("[data-none]")).toHaveCount(0);
  await play.getByRole("button", { name: "8", exact: true }).click();
  await expect(play.getByText("8 is not the sum of a run of two or more.")).toBeVisible();
  await play.getByRole("button", { name: "15", exact: true }).click();
  await expect(play.getByText("15 = 1 + 2 + 3 + 4 + 5")).toBeVisible();
  await expect(play.locator("[data-none]")).toHaveText(["8"]);
  await expect(play.getByRole("group", { name: "Each number larger by" })).toHaveCount(0);
  await expect(further.locator("[data-none]")).toHaveText(["1", "2", "4", "8", "16", "32", "64"]);
  await expect(own.locator("[data-none]")).toHaveText(["1", "2", "3", "5", "7", "11", "13", "17", "19", "23", "29", "31", "37"]);
  await own.getByRole("button", { name: "1", exact: true }).first().click();
  await expect(own.locator("[data-none]")).toHaveText(["1", "2", "4", "8", "16", "32"]);
});

test("on a phone every number of the table stays in its ring", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/guide/a-question-of-your-own");
  const last = page.locator(".runs").nth(1).getByRole("button", { name: "100", exact: true });
  const [ring, digits] = await last.evaluate((b) => {
    const r = document.createRange();
    r.selectNodeContents(b);
    return [b.getBoundingClientRect(), r.getBoundingClientRect()].map(({ width, height }) => ({ width, height }));
  });
  expect(digits.width).toBeLessThan(ring.width);
  expect(digits.height).toBeLessThan(ring.height);
});
