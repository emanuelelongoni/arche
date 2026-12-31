// The four lights of the site: design/lights.css and lib/light.ts.
import { expect, test, type Page } from "@playwright/test";

const at = async (page: Page, hour: number, path: string) => {
  await page.clock.install({ time: new Date(2026, 11, 31, hour, 10) });
  await page.goto(path);
};
/** How light a colour is, 0 to 1. */
const lum = (
  page: Page,
  selector: string,
  what: "color" | "backgroundColor" | "fill",
) =>
  page
    .locator(selector)
    .first()
    .evaluate((e, what) => {
      const c = document
        .createElement("canvas")
        .getContext("2d", { willReadFrequently: true })!;
      c.fillStyle = getComputedStyle(e)[what as "color"];
      c.fillRect(0, 0, 1, 1);
      const [r, g, b] = c.getImageData(0, 0, 1, 1).data;
      return (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255;
    }, what);

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";

for (const [hour, light] of [
  [7, "morning"],
  [12, "day"],
  [18, "evening"],
  [2, "night"],
] as const)
  test(`at ${hour} the site is in the light of the ${light}`, async ({
    page,
  }) => {
    await at(page, hour, READING);
    await expect(page.locator("html")).toHaveAttribute("data-light", light);
    const [paper, ink] = [
      await lum(page, "body", "backgroundColor"),
      await lum(page, "h1", "color"),
    ];
    if (light === "night") expect(ink - paper).toBeGreaterThan(0.6);
    else expect(paper - ink).toBeGreaterThan(0.6);
  });

test("at night a picture stands on the dark page, and its dark points are darker than its light ones", async ({
  page,
}) => {
  await at(page, 23, READING);
  await expect(page.locator(".fig").first()).toHaveCSS(
    "background-color",
    "rgba(0, 0, 0, 0)",
  );
  expect(await lum(page, ".fig .a", "fill")).toBeLessThan(
    (await lum(page, ".fig .b", "fill")) - 0.2,
  );
  expect(await lum(page, ".fig .a", "fill")).toBeGreaterThan(
    (await lum(page, "body", "backgroundColor")) + 0.3,
  );
  await page.goto("/read/dev.ana.contract.banach.repeating-a-step");
  expect(await lum(page, ".plate:not(.bench)", "backgroundColor")).toBeLessThan(
    0.3,
  );
  expect(await lum(page, ".plate:not(.bench)", "color")).toBeGreaterThan(0.7);
});

test("a picture whose words call something black lies on a light sheet", async ({
  page,
}) => {
  await at(page, 23, "/read/dev.grp.actions.orbit-counting.colourings");
  const black = '[data-said~="shade"].fig';
  expect(
    (await lum(page, black, "backgroundColor")) -
      (await lum(page, black, "color")),
  ).toBeGreaterThan(0.5);
});

test("the accent is another one in each light", async ({ page }) => {
  const seen = new Set<string>();
  for (const hour of [7, 12, 18, 23]) {
    await page.clock.setFixedTime(new Date(2026, 11, 31, hour, 10));
    await page.goto(READING);
    seen.add(
      await page
        .locator(".fig .a")
        .first()
        .evaluate((e) => getComputedStyle(e).fill),
    );
  }
  expect(seen.size).toBe(4);
});

test("a chapter of an inquiry and a treatise take the light of the night", async ({
  page,
}) => {
  await at(page, 23, "/inquiry/alternating/1");
  expect(
    (await lum(page, ".inq__page h1", "color")) -
      (await lum(page, ".inq", "backgroundColor")),
  ).toBeGreaterThan(0.6);
  await page.goto("/treatise/table");
  expect(
    (await lum(page, ".treatise h1", "color")) -
      (await lum(page, ".treatise", "backgroundColor")),
  ).toBeGreaterThan(0.6);
  await expect(page.locator(".treatise canvas")).not.toHaveCSS(
    "filter",
    "none",
  );
  // This one says "Black means zero", so black stays black.
  await page.goto("/treatise/zero");
  await expect(page.locator(".treatise canvas")).toHaveCSS("filter", "none");
  expect(
    (await lum(page, ".treatise", "backgroundColor")) -
      (await lum(page, ".treatise h1", "color")),
  ).toBeGreaterThan(0.5);
});

test("the board of a proof keeps its own colours at night", async ({
  page,
}) => {
  await at(page, 23, "/read/dev.ana.contract.banach.repeating-a-step");
  expect(
    (await lum(page, ".bench", "color")) -
      (await lum(page, ".bench", "backgroundColor")),
  ).toBeGreaterThan(0.6);
});

test("handwriting can be read at night on the page and on paper that stays light", async ({
  page,
}) => {
  const write = async (x: number, y: number) => {
    const cdp = await page.context().newCDPSession(page);
    for (let i = 0; i <= 12; i++)
      await cdp.send("Input.dispatchMouseEvent", {
        type:
          i === 0 ? "mousePressed" : i === 12 ? "mouseReleased" : "mouseMoved",
        x: x + 5 * i,
        y,
        button: "left",
        buttons: i === 12 ? 0 : 1,
        pointerType: "pen",
        force: 0.5,
        clickCount: 1,
      });
  };
  await at(page, 23, READING);
  await expect(page.locator(".case")).toBeVisible();
  const box = (await page.locator("h1").first().boundingBox())!;
  await write(box.x + 40, box.y + 20);
  await expect(page.locator(".layer__ink g path")).toHaveCount(1);
  expect(await lum(page, ".layer__ink g path", "fill")).toBeGreaterThan(0.7);
  await page.goto("/treatise/zero");
  await expect(page.locator(".case")).toBeVisible();
  const head = (await page.locator("h1").first().boundingBox())!;
  await write(head.x + 40, head.y + 20);
  await expect(page.locator(".layer__ink g path")).toHaveCount(1);
  expect(await lum(page, ".layer__ink g path", "fill")).toBeLessThan(0.3);
  // This piece turns dark at night, so the ink on it is light.
  await page.goto("/inquiry/alternating/1");
  await expect(page.locator(".case")).toBeVisible();
  const piece = page.locator(".inq__piece").first();
  await piece.scrollIntoViewIfNeeded();
  const p = (await piece.boundingBox())!;
  await write(p.x + p.width / 2 - 30, p.y + 6);
  await expect(page.locator(".layer__ink g path")).toHaveCount(1);
  expect(await lum(page, ".layer__ink g path", "fill")).toBeGreaterThan(0.7);
});

test("a printed page is day", async ({ page }) => {
  await at(page, 23, READING);
  await page.emulateMedia({ media: "print" });
  expect(await lum(page, "h1", "color")).toBeLessThan(0.3);
});
