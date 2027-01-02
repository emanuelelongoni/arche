import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const at = (id: string) => `/read/dev.lin.${id}`;
const plate = (page: Page, n = 0) => page.locator(".plate").nth(n);
const slider = (p: Locator, name: string | RegExp) => p.getByRole("slider", { name });
const take = (p: Locator, name: string) => p.getByRole("button", { name, exact: true }).click();
const press = async (s: Locator, key: string, times: number) => {
  for (let i = 0; i < times; i++) await s.press(key);
};

test("sides slide to a box above the line or below it, by hand and by key", async ({ page }) => {
  await open(page, at("det.sign.two-squares"));
  const p = plate(page);
  await take(p, "the other order");
  const pull = async (name: string, dx: number, dy: number) => {
    const grip = slider(p, name);
    await grip.scrollIntoViewIfNeeded();
    const g = (await grip.locator("circle").last().boundingBox())!;
    const scale = (await p.locator("svg.sheet2").boundingBox())!.width / 480;
    const [x, y] = [g.x + g.width / 2, g.y + g.height / 2];
    await page.mouse.move(x, y);
    await page.mouse.down();
    await page.mouse.move(x + dx * 38 * scale, y - dy * 38 * scale, { steps: 8 });
    await page.mouse.up();
  };
  await pull("Slide w along v", -3, -6);
  await pull("Slide v along w", 0, -2);
  await expect(p.locator(".big")).toHaveText("The box ends 5 below the line.");
  await slider(p, "Slide v along w").press("ArrowRight");
  await expect(p.locator(".big")).not.toContainText("The box ends");
  await take(p, "on one line");
  await press(slider(p, "Slide v along w"), "ArrowLeft", 6);
  await expect(p.locator(".big")).toContainText("There is no box");
});

test("worths add up for −1, and then the post may stand anywhere", async ({ page }) => {
  await open(page, at("det.sign.two-squares"));
  const [p, q] = [plate(page, 1), plate(page, 2)];
  await expect(p.locator(".big")).toHaveText("The sum is 4 too large.");
  await press(slider(p, "The worth of a lower box"), "ArrowLeft", 8);
  await expect(p.locator(".big")).toHaveText("Here the worths add up.");
  await press(slider(p, "The height of the box for w′"), "ArrowLeft", 3);
  await expect(p.locator(".big")).toHaveText("Here the worths add up.");
  // The walk has a worth of its own, so that it does not open with the answer.
  await expect(q.locator(".big")).toHaveText("The sum is 10.5.");
  await press(slider(q, "The worth of a lower box"), "ArrowLeft", 8);
  await expect(q.locator(".big")).toHaveText("The sum is 5.5.");
  await press(slider(q, "The post O"), "ArrowRight", 9);
  await press(slider(q, "The post O"), "ArrowUp", 2);
  await expect(q.locator(".big")).toHaveText("The sum is 5.5.");
  await press(slider(q, "The worth of a lower box"), "ArrowRight", 8);
  await expect(q.locator(".big")).not.toHaveText("The sum is 5.5.");
});
