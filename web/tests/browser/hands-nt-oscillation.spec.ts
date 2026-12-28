import { expect, test } from "@playwright/test";
import { open } from "./plates";

const READING = "/read/dev.nt.oscillation.littlewood.no-table";

test("near the start enough waves make up for the drift", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The number of waves" }) });
  await expect(plate.locator(".big")).toHaveText("Together they lift the primes by 0.29. The drift is 1.");
  await plate.getByRole("button", { name: "50 waves" }).click();
  await expect(plate.locator(".big")).toHaveText("Together they lift the primes by 1.08, more than the drift.");
  await plate.getByRole("button", { name: "10 waves" }).click();
  await plate.getByRole("slider").focus();
  await page.keyboard.press("ArrowLeft");
  await expect(plate).toContainText("Take the first 9 waves.");
  await expect(plate).toContainText("Even all in step they could not make up for the drift.");
});

test("the more waves shall come back, the longer one waits", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The time u" }) });
  const wait = plate.getByRole("button", { name: "Wait for the first return" });
  await wait.click();
  await expect(plate.locator(".big")).toHaveText("The first three are back, within a tenth of a turn.");
  await expect(plate).toContainText("The time 1.77 belongs to an x of about 6.");
  await plate.getByRole("button", { name: "7", exact: true }).click();
  await wait.click();
  await expect(plate.locator(".big")).toHaveText("The first seven are back, within a tenth of a turn.");
  await expect(plate).toContainText("No table reaches so far");
  await plate.getByRole("button", { name: "Back to the start" }).click();
  await expect(plate.locator(".big")).toContainText("This is the start.");
});
