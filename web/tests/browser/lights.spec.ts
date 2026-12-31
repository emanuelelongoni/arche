// The four lights of the site: design/lights.css and lib/light.ts.
import { expect, test, type Page } from "@playwright/test";

const at = async (page: Page, hour: number, path: string) => {
  await page.clock.install({ time: new Date(2026, 11, 31, hour, 10) });
  await page.goto(path);
};
/** How light a colour is, 0 to 1. */
const lum = (page: Page, selector: string, what: "color" | "backgroundColor") =>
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
  expect(await lum(page, ".plate", "backgroundColor")).toBeGreaterThan(0.7);
  expect(await lum(page, ".plate", "color")).toBeLessThan(0.3);
  expect(await lum(page, ".fig:not(.plate *)", "backgroundColor")).toBeGreaterThan(0.7);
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
