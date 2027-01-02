import { expect, test } from "@playwright/test";
import { FACE_PLAN, FIRST_FACE } from "../../lib/faces/faces";
import { plus } from "../../lib/days/days";

// A picture that watches its own size, or moves, hears once more when it is taken off the page. React
// has let go of its elements by then, and may come to the clean-up only after that, as Safari often
// does. Here React's own messages arrive late, so that it always does.
const face = (id: (typeof FACE_PLAN)[number]) => plus(FIRST_FACE, FACE_PLAN.indexOf(id));
for (const [what, from, picture, link, day] of [
  ["the staircase", "/day/2026-12-25", "main svg[role=img]", "Archē, to the front page"],
  ["the solid", "/day/2026-12-31", "main canvas", "Archē, to the front page"],
  ["a view", "/views/is-a-case-of", "main canvas", "Archē, to the front page"],
  ["another view", "/views/throws-light-on", "main canvas", "Reference"],
  ["the formulas", "/", ".formulas", "Reference", face("formulas")],
  ["the hinge", "/", ".hinge", "Reference", face("hinge")],
]) {
  test(`nothing breaks when a reader leaves ${what}`, async ({ page }) => {
    const broken: string[] = [];
    page.on("pageerror", (e) => broken.push(e.message));
    await page.addInitScript(() => {
      const post = MessagePort.prototype.postMessage;
      MessagePort.prototype.postMessage = function (...words: unknown[]) {
        setTimeout(() => post.apply(this, words as Parameters<typeof post>), (window as { late?: boolean }).late ? 150 : 0);
      };
    });
    if (day) await page.clock.setSystemTime(new Date(`${day}T12:00:00+01:00`));
    await page.goto(from!);
    const shown = page.locator(picture!).first();
    await shown.scrollIntoViewIfNeeded();
    await expect.poll(() => shown.evaluate((e) => e.getBoundingClientRect().width)).toBeGreaterThan(300);
    // Until it has been drawn for the first time.
    await page.waitForTimeout(500);
    const old = (await shown.elementHandle())!;
    await page.evaluate(() => Object.assign(window, { late: true }));
    await page.getByRole("link", { name: link, exact: true }).first().click();
    await expect.poll(() => old.evaluate((e) => e.isConnected)).toBe(false);
    await page.waitForTimeout(500);
    expect(broken).toEqual([]);
  });
}
