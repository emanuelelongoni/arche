import { expect, test, type Page } from "@playwright/test";

type Space = { frame: number; camera: { yaw: number; zoom: number }; at: number[][]; scene: { items: number[] } };
const space = <T>(page: Page, f: (s: Space) => T) => page.evaluate(`(${f.toString()})(window.space)`) as Promise<T>;
/** Until the picture is there and nothing moves. */
const still = async (page: Page) => {
  await page.waitForFunction(() => !!(window as unknown as { space?: Space }).space);
  await expect.poll(() => space(page, (s) => s.frame), { timeout: 15_000 }).toBe(0);
};
const side = (page: Page) => page.getByRole("complementary", { name: "What is chosen" });
const bar = (page: Page) => page.getByRole("navigation", { name: "Views of the catalogue" });

test("one bar leads from the map through every view to Reference", async ({ page }) => {
  await page.goto("/map");
  for (const [tab, title] of [
    ["Rests on", "What rests on what"],
    ["Throws light on", "What throws light on what"],
    ["Is a case of", "What is a case of what"],
    ["Is made of", "What is made of what"],
    ["Is proved by", "What is proved by what"],
  ]) {
    await bar(page).getByRole("link", { name: tab }).click();
    await expect(page.getByRole("heading", { level: 1, name: title })).toBeVisible();
    await expect(bar(page).getByRole("link", { name: tab })).toHaveAttribute("aria-current", "page");
  }
  await bar(page).getByRole("link", { name: "Reference" }).click();
  await expect(page).toHaveURL("/library");
  await expect(page.getByRole("heading", { name: "Reference", level: 1 })).toBeVisible();
  await expect(bar(page)).toHaveCount(0);
});

test("the mountain shows the way to a goal, shorter by what one knows, and the address keeps it", async ({ page }) => {
  await page.goto("/views/rests-on");
  await side(page).getByRole("button", { name: "Sylow’s theorems" }).click();
  const head = side(page).getByRole("heading", { name: /On the way/ });
  const many = async () => Number(/\d+/.exec(await head.innerText())![0]);
  const all = await many();
  expect(all).toBeGreaterThan(10);
  await side(page).getByRole("listitem").nth(8).getByRole("button").click();
  await side(page).getByRole("button", { name: "I know this" }).click();
  await expect.poll(many).toBeLessThan(all);
  const less = await many();
  await expect(page).toHaveURL(/to=dev\.grp\.sylow.*know=dev\./);
  await page.reload();
  await expect.poll(many).toBe(less);
  // Back from a reading, everything is as it was.
  await side(page).getByRole("listitem").first().getByRole("button").click();
  await side(page).getByRole("link", { name: "Read it" }).click();
  await expect(page).toHaveURL(/\/read\//);
  await page.goBack();
  await expect(side(page).getByRole("link", { name: "Read it" })).toBeVisible();
  await page.keyboard.press("Escape");
  await expect.poll(many).toBe(less);
});

test("a statement is found by its name, in the picture and in words", async ({ page }) => {
  await page.goto("/views/throws-light-on");
  await side(page).getByRole("searchbox").fill("uniform fibres");
  await side(page).getByRole("button", { name: "Uniform fibres", exact: true }).click();
  await expect(side(page).getByRole("heading", { name: "Throws light on", exact: true })).toBeVisible();
  await expect(side(page).getByRole("listitem").filter({ hasText: "Lagrange" }).first()).toBeVisible();
  await expect(page).toHaveURL(/at=grp\.order\.uniform-fibres/);
});

test("a small mobile comes into the hall when one asks for it", async ({ page }) => {
  await page.goto("/views/is-a-case-of");
  await still(page);
  const data = (await (await page.request.get("/views/data/is-a-case-of")).json()) as { items: { id: string }[] };
  const hanging = new Set(await space(page, (s) => s.scene.items));
  const absent = data.items.findIndex((_, i) => !hanging.has(i));
  await page.goto(`/views/is-a-case-of?at=${data.items[absent].id}`);
  await still(page);
  expect(await space(page, (s) => s.scene.items)).toContain(absent);
  await side(page).getByRole("button", { name: "Close" }).click();
  await side(page).getByRole("button", { name: "Topology" }).click();
  await still(page);
  await expect(page).toHaveURL(/in=top/);
});

test("the picture answers to the keyboard and to the finger", async ({ page }) => {
  await page.goto("/views/is-made-of");
  await still(page);
  const canvas = page.locator(".view canvas");
  await canvas.focus();
  const before = await space(page, (s) => ({ ...s.camera }));
  await page.keyboard.press("ArrowLeft");
  await page.keyboard.press("+");
  const after = await space(page, (s) => ({ ...s.camera }));
  expect(after.yaw).toBeGreaterThan(before.yaw);
  expect(after.zoom).toBeGreaterThan(before.zoom);
  await still(page);
  const [x, y] = await space(page, (s) => s.at[0]);
  await canvas.click({ position: { x, y } });
  await expect(side(page).getByRole("link", { name: "Read it" })).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(side(page).getByRole("link", { name: "Read it" })).toHaveCount(0);
});

test("the cloth shows one subject, and what an idea proves", async ({ page }) => {
  await page.goto("/views/is-proved-by");
  const rows = page.locator(".loom tbody tr");
  await expect(rows.first()).toBeVisible();
  const all = await rows.count();
  await page.locator(".loom thead").getByRole("button", { name: "Ring theory" }).click();
  expect(await rows.count()).toBeLessThan(all);
  await rows.first().getByRole("button").click();
  await expect(side(page).locator('a[href^="/atom/"]').nth(2)).toBeVisible();
});

test("on a phone nothing is wider than the screen, and the chosen view shows in the bar", async ({ browser }) => {
  const page = await browser.newPage({ viewport: { width: 390, height: 844 } });
  for (const view of ["rests-on", "is-made-of", "is-proved-by"]) {
    await page.goto(`/views/${view}`);
    await expect(side(page).getByRole("searchbox")).toBeVisible();
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
    const box = (await bar(page).locator("[aria-current]").boundingBox())!;
    expect(box.x).toBeGreaterThanOrEqual(0);
    expect(box.x + box.width).toBeLessThanOrEqual(390);
  }
  await page.close();
});
