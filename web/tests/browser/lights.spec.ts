// The four lights of the site: design/lights.css and lib/light.ts.
import { expect, test, type Page } from "@playwright/test";

const at = async (page: Page, hour: number, path: string) => {
  await page.clock.install({ time: new Date(2026, 11, 31, hour, 10) });
  await page.goto(path);
};
/** How light a colour is, 0 to 1. */
const lum = (page: Page, selector: string, what: "color" | "backgroundColor" | "fill") =>
  page.locator(selector).first().evaluate((e, what) => {
    const c = document.createElement("canvas").getContext("2d", { willReadFrequently: true })!;
    c.fillStyle = getComputedStyle(e)[what as "color"];
    c.fillRect(0, 0, 1, 1);
    const [r, g, b] = c.getImageData(0, 0, 1, 1).data;
    return (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255;
  }, what);

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";

for (const [hour, light] of [[7, "morning"], [12, "day"], [18, "evening"], [2, "night"]] as const)
  test(`at ${hour} the site is in the light of the ${light}`, async ({ page }) => {
    await at(page, hour, READING);
    await expect(page.locator("html")).toHaveAttribute("data-light", light);
    const [paper, ink] = [await lum(page, "body", "backgroundColor"), await lum(page, "h1", "color")];
    if (light === "night") expect(ink - paper).toBeGreaterThan(0.6);
    else expect(paper - ink).toBeGreaterThan(0.6);
  });

test("a picture is paper with dark ink at night too, as its caption says", async ({ page }) => {
  await at(page, 23, READING);
  expect(await lum(page, ".fig:not(.plate *)", "backgroundColor")).toBeGreaterThan(0.7);
  await page.goto("/read/dev.ana.contract.banach.repeating-a-step");
  expect(await lum(page, ".plate:not(.bench)", "backgroundColor")).toBeGreaterThan(0.7);
  expect(await lum(page, ".plate:not(.bench)", "color")).toBeLessThan(0.3);
});

test("the board of a proof and a story of the day keep their own colours at night", async ({ page }) => {
  await at(page, 23, "/read/dev.ana.contract.banach.repeating-a-step");
  expect((await lum(page, ".bench", "color")) - (await lum(page, ".bench", "backgroundColor"))).toBeGreaterThan(0.6);
  // The story of this day has pictures on a dark red ground.
  await page.goto("/day/2026-12-30");
  await page.getByRole("button", { name: "Read the story" }).or(page.getByRole("link", { name: "Read the story" })).first().click();
  const ink = () => page.locator("#story").evaluate((e) => [e, e.querySelector(".plate")!].map((x) => getComputedStyle(x).getPropertyValue("--ink")));
  const [story, picture] = await ink();
  expect(picture).toBe(story);
  expect((await lum(page, "#story", "color")) - (await lum(page, "#story", "backgroundColor"))).toBeGreaterThan(0.5);
});

test("handwriting can be read at night on the page and on paper that stays light", async ({ page }) => {
  const write = async (x: number, y: number) => {
    const cdp = await page.context().newCDPSession(page);
    for (let i = 0; i <= 12; i++)
      await cdp.send("Input.dispatchMouseEvent", { type: i === 0 ? "mousePressed" : i === 12 ? "mouseReleased" : "mouseMoved", x: x + 5 * i, y, button: "left", buttons: i === 12 ? 0 : 1, pointerType: "pen", force: 0.5, clickCount: 1 });
  };
  await at(page, 23, READING);
  await expect(page.locator(".case")).toBeVisible();
  const box = (await page.locator("h1").first().boundingBox())!;
  await write(box.x + 40, box.y + 20);
  await expect(page.locator(".layer__ink g path")).toHaveCount(1);
  expect(await lum(page, ".layer__ink g path", "fill")).toBeGreaterThan(0.7);
  await page.goto("/inquiry/coverings/1");
  await expect(page.locator(".case")).toBeVisible();
  const head = (await page.locator("h1").first().boundingBox())!;
  await write(head.x + 40, head.y + 20);
  await expect(page.locator(".layer__ink g path")).toHaveCount(1);
  expect(await lum(page, ".layer__ink g path", "fill")).toBeLessThan(0.3);
});

test("a printed page is day, and paper with inks of its own stays paper", async ({ page }) => {
  await at(page, 23, READING);
  await page.emulateMedia({ media: "print" });
  expect(await lum(page, "h1", "color")).toBeLessThan(0.3);
  await page.emulateMedia({ media: "screen" });
  await page.goto("/views/rests-on");
  expect(await lum(page, "main.view", "backgroundColor")).toBeGreaterThan(0.8);
  expect(await lum(page, "main.view", "color")).toBeLessThan(0.3);
});
