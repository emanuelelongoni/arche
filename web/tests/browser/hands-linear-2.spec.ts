import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const at = (id: string) => `/read/dev.lin.${id}`;
const plate = (page: Page, n = 0) => page.locator(".plate").nth(n);
const slider = (p: Locator, name: string | RegExp) => p.getByRole("slider", { name });
const take = (p: Locator, name: string) => p.getByRole("button", { name, exact: true }).click();

test("own areas: sizes add up or not, and the vectors are pulled by hand and by key", async ({ page }) => {
  await open(page, at("det.sign.two-squares"));
  const p = plate(page);
  await take(p, "two on one side");
  await expect(p.locator(".big")).toContainText("The sizes add up");
  await take(p, "the two squares");
  await expect(p.locator(".big")).toContainText("The sizes do not add up");
  const tip = slider(p, "The vector w′");
  await tip.focus();
  await tip.press("ArrowUp");
  await tip.press("ArrowUp");
  await expect(p.locator(".big")).toContainText("The sizes add up");
  await tip.scrollIntoViewIfNeeded();
  const b = (await tip.boundingBox())!;
  await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2);
  await page.mouse.down();
  await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2 + 120, { steps: 6 });
  await page.mouse.up();
  await expect(p.locator(".big")).toContainText("The sizes do not add up");
});

test("a form is made diagonal from the reader's vector, and the vector with the value 0 is refused", async ({ page }) => {
  await open(page, at("forms.diagonal.table-of-squares"));
  const p = plate(page);
  await expect(p.locator(".big")).toContainText("8s² − 4t²");
  await take(p, "only mixed terms");
  await expect(p.locator(".big")).toContainText("2s² − 2t²");
  await slider(p, "The vector e").press("ArrowDown");
  await expect(p.locator(".big")).toContainText("this step cannot begin with e");
});

test("the lines through a point count the conic on every clock", async ({ page }) => {
  await open(page, at("forms.finite.circle-on-a-clock"));
  const p = plate(page, 1);
  for (const [hours, points] of [["5", "4"], ["7", "8"], ["13", "12"], ["19", "20"]]) {
    await take(p, hours);
    await expect(p).toContainText(`= ${points}.`);
    await expect(p.locator("[data-on]")).toHaveCount(+points);
  }
});

test("a parallelogram can break the rule in one way to measure and never in the usual one", async ({ page }) => {
  await open(page, at("nearest.length.at-most-three"));
  const p = plate(page, 1);
  await expect(p.locator(".big")).toContainText("breaks the rule");
  await take(p, "the usual length");
  await expect(p.locator(".big")).toContainText("obeys the rule");
});

test("the best line is found by two right angles, and laid on demand", async ({ page }) => {
  await open(page, at("nearest.steps.parabola-and-lines"));
  const [l, r] = [slider(plate(page), "Height of the line at −1"), slider(plate(page), "Height of the line at 1")];
  for (let i = 0; i < 8; i++) await l.press("ArrowUp");
  for (let i = 0; i < 5; i++) await r.press("ArrowDown");
  await expect(plate(page).locator(".big")).toContainText("This is the best line");
  await open(page, at("nearest.best.three-points"));
  await plate(page).getByRole("button", { name: "Lay it best" }).click();
  await expect(plate(page).locator(".big")).toContainText("no line does better");
  await slider(plate(page), "The line at x = 0").press("ArrowUp");
  await expect(plate(page).locator(".big")).not.toContainText("no line does better");
});

test("three equations with their tests, and an operator and its adjoint", async ({ page }) => {
  await open(page, at("spectral.adjoint.tests-for-an-equation"));
  await expect(plate(page).locator(".big")).toContainText("= 7 =");
  const p = plate(page, 1);
  await expect(p.locator(".big")).toContainText("The test is passed");
  await slider(p, "Right side of equation 3").press("ArrowRight");
  await expect(p.locator(".big")).toContainText("There is no solution");
  await take(p, "no test");
  await expect(p.locator(".big")).toContainText("The solution is");
});

test("a turned basis falls into its triangle, and two turns of a ball find their axis", async ({ page }) => {
  await open(page, at("spectral.normal.row-and-column"));
  for (let i = 0; i < 15; i++) await slider(plate(page), "Turn the basis").press("ArrowRight");
  await expect(plate(page).locator(".big")).toContainText("A triangle");
  await open(page, at("spectral.orthogonal.two-turns"));
  await expect(plate(page, 1).locator(".big")).toContainText("120°");
});

test("a picture is painted by hand and by key, and its terms are counted", async ({ page }) => {
  await open(page, at("svd.compress.fifty-terms"));
  const p = plate(page);
  await take(p, "a diagonal");
  for (let i = 0; i < 10; i++) await slider(p, "Number of terms").press("ArrowRight");
  await expect(p.locator(".pics__say")).toContainText("rank 10");
  const cells = p.locator(".pic--own [data-cell]");
  await cells.nth(0).focus();
  await page.keyboard.press("Space");
  await expect(p.locator(".pics__say")).toContainText("rank 9");
  await page.keyboard.press("ArrowRight");
  await expect(cells.nth(1)).toBeFocused();
  await cells.nth(11).click();
  await expect(p.locator(".pics__say")).toContainText("rank 8");
});

test("a map is taken apart in two steps, and the nearest cross is found", async ({ page }) => {
  await open(page, at("svd.polar.hidden-turn"));
  await expect(plate(page).locator(".big")).toContainText("26.57° to the right");
  await take(plate(page), "with a reflection");
  await expect(plate(page).locator(".big")).toContainText("a reflection");
  await take(plate(page), "the shear");
  const p = plate(page, 1);
  for (let i = 0; i < 13; i++) await slider(p, "Turn the cross Q").press("ArrowLeft");
  await expect(p.locator(".big")).toContainText("nothing is nearer");
});

test("a rule for tensors is tested, and a table falls into products", async ({ page }) => {
  await open(page, at("tensors.universal.place-for-pairs"));
  const p = plate(page, 1);
  await expect(p.locator(".big")).toContainText("One tensor, two values");
  await take(p, "area with a sign");
  await expect(p.locator(".big")).toContainText("always");
  await open(page, at("tensors.rank.tables-for-adding"));
  await expect(plate(page).locator(".big")).toContainText("Two products");
  await slider(plate(page), "Row 1, column 1").press("ArrowRight");
  await expect(plate(page).locator(".big")).toContainText("Three products");
});

test("ranks are judged, and the six matrices are collected", async ({ page }) => {
  await open(page, at("canonical.chains.impossible-ranks"));
  const p = plate(page, 1);
  await expect(p.locator(".big")).toContainText("lengths 4 and 3");
  await take(p, "7, 5, 2, 0, 0");
  await expect(p.locator(".big")).toHaveText("No.");
  await open(page, at("canonical.cyclic.six-of-168"));
  const q = plate(page, 1);
  await take(q, "a shear");
  await take(q, "the identity");
  await expect(q).toContainText("You have met 3 of the six");
});

test("four derivatives bring a function back", async ({ page }) => {
  await open(page, at("canonical.primary.four-derivatives"));
  const p = plate(page, 1);
  const first = await p.locator(".big").innerText();
  const press = p.getByRole("button", { name: "Take the derivative" });
  await press.click();
  await expect(p.locator(".big")).not.toHaveText(first);
  for (let i = 0; i < 3; i++) await press.click();
  expect(await p.locator(".big").innerText()).toBe(first);
});

test("the nearest map: the cross lies at the best place also when the map is what moves", async ({ page }) => {
  await open(page, at("svd.polar.hidden-turn"));
  const steps = page.locator(".plate", { has: page.getByRole("button", { name: "after P and U" }) });
  const near = page.locator(".plate", { has: page.getByRole("button", { name: "a reflected cross" }) });
  const cross = slider(near, "Turn the cross Q");
  await cross.focus();
  for (let i = 0; i < 7; i++) await cross.press("ArrowLeft");
  await expect(near).not.toContainText("and nothing is nearer");
  await take(steps, "after P and U");
  await slider(steps, "The image of (0, 1)").press("ArrowLeft");
  await expect(near).toContainText("add up to about 0.127, and nothing is nearer.");
  await expect(near).toContainText("Q ≈");
  await take(near, "a reflected cross");
  await expect(near).not.toContainText("and nothing is nearer");
});

test("the point lands on the roots of the determinant, and the curve stays in the picture", async ({ page }) => {
  await open(page, at("canonical.fields.a-real-one"));
  const p = page.locator(".plate", { has: page.getByRole("button", { name: "two bad numbers" }) });
  await take(p, "two bad numbers");
  const r = slider(p, "The number r");
  await r.focus();
  for (let i = 0; i < 12; i++) await r.press("ArrowLeft");
  await expect(p).toContainText("For the root r ≈ 0.4142 the determinant of X + rY is 0.");
  await expect(p.locator(".big")).toContainText("This r will not do.");
  const heights = (await p.locator(".mix__curve").getAttribute("d"))!.match(/ -?[\d.]+/g)!.map(Number);
  expect(Math.min(...heights)).toBeGreaterThanOrEqual(0);
  expect(Math.max(...heights)).toBeLessThanOrEqual(300);
});
