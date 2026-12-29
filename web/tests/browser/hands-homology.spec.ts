import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, holds: string) => page.locator(".plate", { has: page.locator(holds) });

test("triangles are turned over until the shell has no rim", async ({ page }) => {
  await open(page, "/read/dev.top.simplicial.boundary.no-rim");
  const signs = plate(page, "svg .turn");
  await expect(signs).toContainText("4 edges are counted twice, and 2 cancel.");
  await signs.locator("button", { hasText: "a, c, d" }).click();
  await signs.locator("button", { hasText: "a, b, c" }).click();
  await expect(signs).toContainText("Every edge cancels.");
});

test("a trip on the tyre, and the fields that are cut out", async ({ page }) => {
  await open(page, "/read/dev.top.simplicial.torus.seven-towns");
  const plates = plate(page, "svg.tyre");
  await expect(plates).toHaveCount(2);
  await expect(plates.nth(0)).toContainText("The sum is (3, 2).");
  await plates.nth(0).getByRole("button", { name: "A new trip from here" }).click();
  await expect(plates.nth(0)).toContainText("You have not left the town.");
  const fields = plates.nth(1).locator("svg [role=button]");
  await fields.nth(0).focus();
  await page.keyboard.press("Enter");
  await expect(plates.nth(1)).toContainText("The trip is still a border.");
  await fields.nth(3).click();
  await expect(plates.nth(1)).toContainText("Now the trip is no border any more.");
  await plates.nth(1).getByRole("button", { name: "Put all fields back" }).click();
  await expect(plates.nth(1)).toContainText("Nothing is cut out");
});

test("two tubes see the trip along the tyre, and a surface keeps its thick edges", async ({ page }) => {
  await open(page, "/read/dev.top.simplicial.mayer-vietoris.two-tubes");
  const trip = plate(page, "svg.tyre");
  await expect(trip).toContainText("The connecting map sees your trip.");
  await trip.getByRole("button", { name: "around two fields" }).click();
  await expect(trip).toContainText("The connecting map sends your trip to 0.");
  const surface = plate(page, "svg .turn");
  await expect(surface).toContainText("10 edges cancel, and 5 are left, each twice.");
  await surface.locator("svg [role=button]").nth(0).click();
  await expect(surface).toContainText("It is never 0.");
});

test("a walk on the finer net and its image", async ({ page }) => {
  await open(page, "/read/dev.top.cohomology.subdivision.finer-net");
  const walk = plate(page, "svg.finer");
  await expect(walk).toContainText("Between them lie 13 small triangles.");
  await walk.getByRole("button", { name: "along old edges" }).click();
  await expect(walk).toContainText("Nothing lies between them.");
  await walk.getByRole("button", { name: "A new walk from here" }).click();
  await expect(walk).toContainText("You have not set out yet.");
  await expect(walk.getByRole("button", { name: "One step back" })).toBeDisabled();
  await walk.locator("svg [role=button]").first().click();
  await expect(walk).toContainText("Your walk has one step.");
});

test("labels are changed, and one room always remains", async ({ page }) => {
  await open(page, "/read/dev.top.simplicial.brouwer.crumpled-sheet");
  const labels = plate(page, "svg.labels");
  await expect(labels.locator(".big")).toHaveText("3 minus 2 is 1.");
  const corners = labels.locator("svg [role=button]");
  await expect(corners).toHaveCount(22);
  for (let i = 0; i < 22; i += 3) {
    await corners.nth(i).click();
    await expect(labels.locator(".big")).toHaveText(/^\d+ minus \d+ is 1\.$/);
    const [same, other] = (await labels.locator(".big").innerText()).match(/\d+/g)!.map(Number);
    expect(same - other).toBe(1);
    await expect(labels.locator(".room[data-sense='1']")).toHaveCount(same);
  }
  await labels.getByRole("button", { name: "from a turn by a third" }).click();
  await expect(labels).toContainText("The only point that stays is the centre");
});

test("a closed line is pulled across a point, and its class changes", async ({ page }) => {
  await open(page, "/read/dev.top.singular.simplicial.no-corners");
  const loop = plate(page, "svg.ownloop");
  await expect(loop.locator(".big")).toHaveText("Around p: 1. Around q: 0.");
  await loop.getByRole("slider", { name: "Dot 4 of the line" }).focus();
  for (let i = 0; i < 11; i++) await page.keyboard.press("ArrowLeft");
  await expect(loop.locator(".big")).toHaveText("Stop. The line runs into p.");
  for (let i = 0; i < 6; i++) await page.keyboard.press("ArrowLeft");
  await expect(loop).toContainText("At the beginning the numbers were 1 and 0.");
  await loop.getByRole("button", { name: "between the points" }).click();
  await expect(loop).toContainText("so the line is a border.");
});
