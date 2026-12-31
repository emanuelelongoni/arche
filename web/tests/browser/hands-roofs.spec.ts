import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const slide = async (page: Page, name: string, key: string, times: number, nth = 0) => {
  await page.getByRole("slider", { name, exact: true }).nth(nth).focus();
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
};

test("curves of roofs: strides and squares, and the factor is kept from one to the other", async ({ page }) => {
  await open(page, "/read/dev.ana.fractals.roof-length.shorter-steps");
  const [strides, paper] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(strides).toContainText("The last halving of the strides has added nothing.");
  await slide(page, "m", "ArrowRight", 1);
  await expect(strides).toContainText("Up and down: 1.5");
  await expect(paper).toContainText("And still the length is infinite.");
  await slide(page, "r", "ArrowLeft", 10);
  await expect(strides).toContainText("add up to 5");
  await expect(paper).toContainText("the length is finite");
  await slide(page, "n", "ArrowLeft", 3);
  await expect(paper).toContainText("1 square");
  await slide(page, "m", "ArrowLeft", 3);
  await expect(strides).toContainText("One stride goes from end to end");
});
