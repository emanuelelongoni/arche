import { expect, test } from "@playwright/test";

type Name = { x: number; y: number; width: number };
type Labels = Record<string, Name>;

for (const width of [390, 1440]) {
  test(`landscape names follow a drag and stay selectable at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    await page.emulateMedia({ reducedMotion: "reduce" });
    // Observe the actual baselines painted by the app, in CSS pixels. A
    // screenshot of the land at rest cannot catch a jump during a swipe.
    await page.addInitScript(() => {
      const draw = CanvasRenderingContext2D.prototype.fillText;
      const names: Labels = {};
      Object.assign(window, { namesOnLand: names });
      CanvasRenderingContext2D.prototype.fillText = function (name, x, y, ...rest) {
        // The names stand on a layer of their own, which is laid on the land.
        names[name] = { x, y, width: this.measureText(name).width };
        draw.call(this, name, x, y, ...rest);
      };
    });
    const frame = () => page.evaluate(async () => {
      await new Promise(requestAnimationFrame);
      return (window as Window & { namesOnLand?: Labels }).namesOnLand!;
    });
    await page.goto("/way");
    const canvas = page.locator("#demo canvas[role]");
    await expect(canvas).toBeVisible();
    await canvas.scrollIntoViewIfNeeded();
    await page.evaluate(() => document.fonts.ready);
    await expect.poll(async () => (await frame()).Analysis).toBeTruthy();
    const box = (await canvas.boundingBox())!;
    const x = box.x + box.width / 2, y = box.y + box.height / 2;
    await page.mouse.move(x, y);
    await page.mouse.down();
    let before = await frame();
    expect(before).not.toHaveProperty("Chemistry");
    expect(before).not.toHaveProperty("Techniques");
    const initial = before.Analysis;
    let jump = 0;
    for (let amount = 5; amount <= 125; amount += 5) {
      await page.mouse.move(x + amount, y);
      const after = await frame();
      for (const [label, p] of Object.entries(after)) {
        const old = before[label];
        jump = Math.max(jump, Math.hypot(p.x - old.x, p.y - old.y));
        expect(Math.min(p.x, box.width - p.x) - p.width / 2, label).toBeGreaterThan(0);
      }
      before = after;
    }
    await page.mouse.up();
    expect(jump).toBeLessThan(12);
    const point = before.Analysis;
    expect(Math.hypot(point.x - initial.x, point.y - initial.y)).toBeGreaterThan(3);
    const position = { x: point.x, y: point.y - 5 };
    await canvas.hover({ position });
    await expect(page.getByRole("tooltip")).toHaveText("Analysis");
    await canvas.click({ position });
    await expect(page.locator(".wood .crumb b")).toHaveText("Analysis");
    await expect(page.locator('.wood [data-show="subject-analysis"]')).toBeVisible();
  });
}

test("a pointer on the land before it is first drawn breaks nothing", async ({ page }) => {
  const thrown: string[] = [];
  page.on("pageerror", (e) => thrown.push(e.message));
  // Nothing is drawn until the test says so.
  await page.addInitScript(() => {
    const draw = window.requestAnimationFrame.bind(window);
    const waiting: FrameRequestCallback[] = [];
    window.requestAnimationFrame = (f) => -waiting.push(f);
    Object.assign(window, { drawNow: () => ((window.requestAnimationFrame = draw), waiting.splice(0).forEach((f) => draw(f))) });
  });
  await page.goto("/way");
  const canvas = page.locator("#demo canvas[role]");
  await expect(canvas).toBeAttached();
  const move = () => canvas.dispatchEvent("pointermove", { pointerType: "mouse", pointerId: 7, clientX: 300, clientY: 300, bubbles: true });
  await move();
  await page.evaluate(() => (window as any).drawNow());
  await page.evaluate(() => new Promise((go) => requestAnimationFrame(() => requestAnimationFrame(go))));
  await move();
  expect(thrown).toEqual([]);
});
