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
  const id = await page.evaluate(() => [...document.querySelectorAll("article > [id]")].at(-1)!.id);
  await page.goto("/privacy");
  await page.goto(`${LONG}#${id}`);
  expect(await page.evaluate("'veil' in document.documentElement.dataset")).toBe(false);
  await expect(page.locator(`[id="${id}"]`)).toBeInViewport();
  expect(await page.evaluate(() => document.documentElement.scrollHeight)).toBe(height);
});
