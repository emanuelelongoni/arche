import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

/** Lets the book go from three degrees and marks two turnovers, 2.06 seconds apart in the exact motion. */
async function measure(rig: Locator) {
  await rig.getByRole("group", { name: "Nudge" }).getByRole("button", { name: "3°", exact: true }).click();
  await rig.getByRole("button", { name: "Let go" }).click();
  const hit = rig.getByRole("button", { name: /^It turned over/ });
  await rig.page().waitForTimeout(1000);
  await hit.click();
  await expect(hit).toHaveText("It turned over again");
  await rig.page().waitForTimeout(1000);
  await hit.click();
  await rig.getByRole("button", { name: "Stop" }).click();
}

test("the lab keeps what was measured, and never deletes a reading", async ({ page }) => {
  await open(page, "/lab/spinning-book");
  await page.getByRole("group", { name: "Expected about the middle axis" }).getByRole("button", { name: "keeps its axis" }).click();
  await measure(page.locator(".rig"));
  const reading = page.getByRole("button", { name: /seconds, cross out$/ });
  await expect(reading).toHaveCount(1);
  await reading.click();
  await page.reload();
  await expect(reading).toHaveAttribute("aria-pressed", "true");
  await expect(page.getByRole("group", { name: "Expected about the middle axis" }).getByRole("button", { name: "keeps its axis" })).toHaveAttribute("aria-pressed", "true");
  await page.getByRole("group", { name: "Seen about the middle axis" }).getByRole("button", { name: "turns over" }).click();
  await expect(page.locator(".rig")).toContainText("You expected otherwise.");
});

test("three nudges allow a prediction, and only the prediction opens the reason", async ({ page }) => {
  await page.addInitScript(() => {
    const readings = [[3, 2.06], [1, 2.64], [0.1, 3.87]].map(([nudge, wait]) => ({ nudge, wait }));
    if (!localStorage.getItem("arche-labs")) localStorage.setItem("arche-labs", JSON.stringify({ book: { expect: {}, saw: {}, readings, said: null } }));
  });
  await open(page, "/lab/spinning-book");
  await expect(page.getByText("What the tilt does")).toHaveCount(0);
  await page.getByRole("textbox", { name: "Seconds" }).fill("2000");
  await page.keyboard.press("Enter");
  await expect(page.locator(".lab__compare")).toContainText("8.8 s");
  await page.getByText("What the tilt does").click();
  await expect(page.getByText("That is why it is the middle one.")).toBeVisible();
});

test("about the short axis there is nothing to time, and the arrow keys turn the view", async ({ page }) => {
  await open(page, "/lab/spinning-book");
  const rig = page.locator(".rig");
  await rig.getByRole("group", { name: "Axis of the pin" }).getByRole("button", { name: "short" }).click();
  await expect(rig.getByRole("button", { name: "Watch the pin" })).toBeDisabled();
  const book = rig.locator(".rig__stage");
  const before = await book.evaluate((c: HTMLCanvasElement) => c.toDataURL());
  await book.focus();
  await page.keyboard.press("ArrowRight");
  await expect.poll(() => book.evaluate((c: HTMLCanvasElement) => c.toDataURL())).not.toBe(before);
});

test("the same bench stands in the reading, answers there and leads to the lab", async ({ page }) => {
  await open(page, "/read/dev.ana.ode.stability.worse-before-better");
  const rig = page.locator(".plate .rig");
  await measure(rig);
  await expect(rig).toContainText("from a nudge of 3°. The calculation says 2.06 s.");
  await rig.getByRole("link", { name: "Find the law yourself, in the lab" }).click();
  await expect(page).toHaveURL(/\/lab\/spinning-book$/);
});

test("on a phone nothing reaches over the edge", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  for (const at of ["/lab", "/lab/spinning-book"]) {
    await open(page, at);
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  }
});
