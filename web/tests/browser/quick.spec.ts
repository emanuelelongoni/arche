import { expect, test } from "@playwright/test";
import { dateAt } from "../../lib/days/days";

const LONG = "/read/dev.ana.contract.banach.one-proof-many-spaces";
/** The parts of a reading that have not been given their true height yet. */
const waiting = "() => document.querySelectorAll('html[data-veil] article > :nth-child(n + 6):not([data-seen])').length";

test("the front page is that of the date where the reader is, and nobody can ask for a later one", async ({ request }) => {
  for (const zone of ["Pacific/Kiritimati", "Pacific/Pago_Pago"]) {
    const answer = await request.get("/", { headers: { "x-vercel-ip-timezone": zone } });
    expect(answer.headers()["cache-control"]).toContain("s-maxage");
    // The date itself stands in the page only in words.
    const day = Number(dateAt(Date.now(), zone).slice(8));
    expect(await answer.text()).toMatch(new RegExp(`day ${day} [A-Z]`));
  }
  expect((await request.get("/front/2031-01-01")).url()).toMatch(/\/$/);
});

test("on a narrow screen a long reading is placed part by part, and then stands whole", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 800 });
  await page.goto(LONG, { waitUntil: "commit" });
  await page.waitForSelector("article");
  await expect.poll(() => page.evaluate("'veil' in document.documentElement.dataset")).toBe(true);
  await expect.poll(() => page.evaluate(`(${waiting})()`)).toBe(0);
  const height = await page.evaluate(() => document.documentElement.scrollHeight);
  // Where the reader does not begin at the top nothing is veiled.
  const id = await page.evaluate(() => [...document.querySelectorAll("article [id^=part-]")].at(-1)!.id);
  await page.goto("/privacy");
  await page.goto(`${LONG}#${id}`);
  expect(await page.evaluate("'veil' in document.documentElement.dataset")).toBe(false);
  await expect(page.locator(`[id="${id}"]`)).toBeInViewport();
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(height);
});

test("the map that was dragged, strip by strip, is the one that is drawn at once", async ({ page }) => {
  await page.goto("/map");
  await page.waitForFunction(() => (window as any).crown?.kept);
  const centre = { x: 500, y: 650 };
  await page.evaluate(() => (window as any).crown.zoom(2.6));
  await page.mouse.move(centre.x, centre.y);
  await page.mouse.down();
  for (let i = 1; i <= 20; i++) await page.mouse.move(centre.x + 9 * i, centre.y - 6 * i);
  // Held for a moment, so that it is not thrown.
  await page.waitForTimeout(300);
  const off = await page.evaluate(() => {
    const e = (window as any).crown;
    const { width, height } = e.canvas;
    const fresh = e.sheet();
    e.onto(fresh, e.kept.view, () => e.drawPlant(e.lit().centre));
    const [a, b] = [e.kept.ctx, fresh].map((c) => c.getImageData(0, 0, width, height).data);
    let n = 0;
    for (let i = 3; i < a.length; i += 4) if (Math.abs(a[i] - b[i]) > 40) n++;
    return n / (width * height);
  });
  expect(off).toBeLessThan(0.0005);
});
