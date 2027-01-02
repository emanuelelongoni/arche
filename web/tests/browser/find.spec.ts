import { expect, test } from "@playwright/test";

const answers = (page: import("@playwright/test").Page) => page.locator(".search__list > li > a");

test("finds while one types, with mathematics in the names, and the address keeps the words", async ({ page }) => {
  await page.goto("/find");
  await page.getByRole("searchbox").fill("lagranges theor");
  await expect(answers(page).first()).toHaveAttribute("href", "/atom/grp.cosets.lagrange");
  await expect(answers(page).first()).toContainText("Statement · ");
  await expect(page).toHaveURL(/\/find\?q=lagranges\+theor$/);
  await page.getByRole("searchbox").fill("x^2+y^2=z^2");
  await expect(answers(page).first()).toContainText("Pythagorean");
  await expect(page.locator(".search__list .katex").first()).toBeVisible();
  await page.getByRole("button", { name: "Exercises" }).click();
  await expect(answers(page).first()).toContainText("Problem");
  await expect(page).toHaveURL(/kind=exercises/);
  await page.reload();
  await expect(page.getByRole("searchbox")).toHaveValue("x^2+y^2=z^2");
  await expect(answers(page).first()).toContainText("Problem");
});

test("arrows go through the answers, typing goes on, and Enter opens the first, also before it is there", async ({ page }) => {
  await page.goto("/find?q=cosets");
  await expect(answers(page).nth(2)).toBeVisible();
  const box = page.getByRole("searchbox");
  await box.press("ArrowDown");
  await expect(answers(page).first()).toBeFocused();
  await page.keyboard.press("ArrowDown");
  await expect(answers(page).nth(1)).toBeFocused();
  await page.keyboard.press("ArrowUp");
  await page.keyboard.press("ArrowUp");
  await expect(box).toBeFocused();
  await page.keyboard.press("ArrowDown");
  await page.keyboard.press("s");
  await expect(box).toBeFocused();
  await box.fill("yoneda lemma core");
  await box.press("Enter");
  await expect(page).toHaveURL(/\/(atom|family)\/cat([.-]yoneda|\.looks\.lemma$)/);
});

test("says what it took a word for, what is not there, and never runs what somebody types", async ({ page }) => {
  await page.goto("/find?q=eigenvlaue");
  await expect(page.getByRole("status")).toContainText("does not know “eigenvlaue”");
  await expect(answers(page).first()).toContainText(/eigenvalue/i);
  await page.getByRole("searchbox").fill("zzzzqqq");
  await expect(page.getByRole("status")).toContainText("Nothing in the library answers");
  await expect(answers(page)).toHaveCount(0);
  await page.getByRole("searchbox").fill('<img src=x onerror="window.ran=1"> group');
  await expect(answers(page).first()).toBeVisible();
  expect(await page.evaluate(() => "ran" in window)).toBe(false);
  expect(await page.locator(".search img").count()).toBe(0);
});

test("Control K opens the search on every kind of page, keeps the focus in it and gives it back", async ({ page }) => {
  for (const at of ["/treatise/bells", "/inquiry/polytopes/1", "/atom/grp.cosets.lagrange", "/map"]) {
    await page.goto(at);
    const sheet = page.getByRole("dialog", { name: "Go to" });
    // The page may still be waking up.
    await expect(async () => {
      if (!(await sheet.count())) await page.keyboard.press("Control+k");
      await expect(sheet.getByRole("searchbox")).toBeFocused({ timeout: 500 });
    }).toPass();
    await page.keyboard.press("Shift+Tab");
    expect(await sheet.evaluate((el) => el.contains(document.activeElement)), at).toBe(true);
    await page.keyboard.press("Tab");
    expect(await sheet.evaluate((el) => el.contains(document.activeElement)), at).toBe(true);
    await page.keyboard.press("Control+k");
    await expect(sheet).toHaveCount(0);
  }
  const bar = page.getByRole("link", { name: "Find anything" });
  await expect(bar.locator("kbd")).toHaveText("Ctrl K");
  await bar.click();
  await page.keyboard.press("Escape");
  await expect(page.getByRole("dialog")).toHaveCount(0);
  await expect(bar).toBeFocused();
});

test("the page behind the search stays where it is, and a press beside the sheet closes it", async ({ page }) => {
  await page.goto("/atom/grp.cosets.lagrange");
  await page.evaluate(() => scrollTo(0, 600));
  await page.keyboard.press("Control+k");
  await expect(page.getByRole("dialog", { name: "Go to" })).toBeVisible();
  await page.mouse.move(8, 700);
  await page.mouse.wheel(0, 900);
  await page.waitForTimeout(200);
  expect(await page.evaluate(() => scrollY)).toBe(600);
  await page.mouse.click(8, 700);
  await expect(page.getByRole("dialog")).toHaveCount(0);
});

test("says of a false claim that it is not true, before one reads it", async ({ page }) => {
  await page.goto("/find?q=is+every+abelian+group+cyclic");
  await expect(page.locator(".search__name", { hasText: /^Not true: Every abelian group is cyclic/ })).toBeVisible();
  await page.goto("/find?q=not+every+extension+splits");
  const split = answers(page).filter({ hasText: "Not every extension splits" }).first();
  await expect(split).toContainText("A false claim");
  await expect(split.locator(".search__name")).not.toContainText("Not true");
});

test("an atom beside the text keeps the keys and the wheel to itself", async ({ page }) => {
  await page.goto("/atom/grp.cosets.lagrange");
  const sheet = page.locator(".sheet");
  const link = page.locator('.page a[href^="/atom/"]:not([data-leave])').locator("visible=true").first();
  await expect(async () => {
    await link.click();
    await expect(sheet).toBeVisible({ timeout: 500 });
  }).toPass();
  await expect(sheet.locator(".sheet__body")).not.toBeEmpty();
  // The way through the page stays with the page, and does not lie over the text of the sheet.
  await expect(sheet.locator(".way").first()).toBeHidden();
  const top = await page.evaluate(() => scrollY);
  const inside = () => sheet.evaluate((el) => el.contains(document.activeElement));
  await page.keyboard.press("PageDown");
  await page.keyboard.press("End");
  await page.keyboard.press("Shift+Tab");
  expect(await inside()).toBe(true);
  await page.keyboard.press("PageDown");
  await page.keyboard.press("Tab");
  expect(await inside()).toBe(true);
  await page.waitForTimeout(300);
  expect(await page.evaluate(() => scrollY)).toBe(top);
  // A formula that is too wide moves sideways, also where the sheet itself has nothing to scroll.
  await sheet.locator(".sheet__body").evaluate((el) => (el.innerHTML = '<div id="wide" style="overflow-x:auto"><div style="width:3000px;height:60px"></div></div>'));
  await page.locator("#wide").hover({ position: { x: 100, y: 30 } });
  await page.mouse.wheel(200, 0);
  await expect.poll(() => page.locator("#wide").evaluate((el) => el.scrollLeft)).toBeGreaterThan(0);
  await page.keyboard.press("Escape");
  await expect(sheet).toHaveCount(0);
});

test("the search covers the window also where a browser knows no popovers", async ({ page }) => {
  await page.addInitScript(() => delete (HTMLElement.prototype as Partial<HTMLElement>).showPopover);
  await page.goto("/atom/grp.cosets.lagrange");
  // Such a browser does not hide what it has not opened.
  await page.addStyleTag({ content: "[popover] { display: block }" });
  await expect(async () => {
    if (!(await page.locator(".going-veil").count())) await page.keyboard.press("Control+k");
    await expect(page.locator(".going-veil")).toHaveCount(1, { timeout: 500 });
  }).toPass();
  const seen = await page.locator(".going-veil").evaluate((el) => el.getBoundingClientRect().height);
  expect(seen).toBe(page.viewportSize()!.height);
});
