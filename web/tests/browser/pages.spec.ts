import { readdirSync } from "node:fs";
import path from "node:path";
import { expect, test, type Locator } from "@playwright/test";

const taught = readdirSync(path.join(import.meta.dirname, "../../../library/pages")).flatMap((f) => (f.endsWith(".md") && f !== "README.md" ? [f.slice(0, -3)] : []));
const button = (at: Locator, name: string) => at.getByRole("button", { name, exact: true });

for (const id of taught)
  test(`${id}: every pile can be worked through, at three widths nothing overflows and no two notes overlap`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    for (const width of [1280, 1010, 390]) {
      await page.setViewportSize({ width, height: 900 });
      await page.goto(`/atom/${id}`);
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
      const over = await page.locator(".aside").evaluateAll((all) => {
        const r = all.filter((x) => (x as HTMLElement).offsetParent).map((x) => x.getBoundingClientRect());
        return r.filter((a, i) => r.some((b, j) => i < j && a.left < b.right - 1 && b.left < a.right - 1 && a.top < b.bottom - 1 && b.top < a.bottom - 1)).length;
      });
      expect(over).toBe(0);
    }
    const piles = page.locator(".pile");
    const n = await piles.count();
    expect(n).toBeGreaterThan(0);
    for (let i = 0; i < n; i++) {
      const p = piles.nth(i);
      for (let k = 0; k < 12 && !(await p.getAttribute("data-shut")); k++) {
        await button(p, "Show me").or(button(p, "Not sure")).click();
        await expect(p.locator(".drill__after, .check__answer")).toBeVisible();
        await button(p, "Next").or(button(p, "Close")).click();
      }
    }
    await expect(page.locator(".pile[data-shut]")).toHaveCount(n);
    await expect(page.locator(".katex-error")).toHaveCount(0);
    expect(errors).toEqual([]);
  });

test("from a neighbour to its sheet, where nothing asks for the reader's hand", async ({ page }) => {
  await page.goto("/atom/grp.cosets.coset-equality");
  await page.locator(".kin a", { hasText: "Different left cosets do not meet" }).click();
  const sheet = page.locator(".sheet");
  await expect(sheet.locator("h1")).toContainText("Left cosets partition the group");
  await expect(sheet.locator(".pile").first()).toBeHidden();
  await expect(sheet.locator(".kin").first()).toBeVisible();
});
