import { expect, test } from "@playwright/test";
import { open } from "./plates";

test("tiles slide on a ring, and one more line changes what can be done", async ({ page }) => {
  await open(page, "/read/dev.comb.nets.group.follow-the-hole");
  const [ring, line, own] = [0, 1, 2].map((i) => page.locator(".plate").nth(i));
  await ring.getByRole("button", { name: "Slide a into the hole" }).click();
  await expect(ring).toContainText("The hole is not at home.");
  await ring.getByRole("button", { name: "Slide a into the hole" }).press("Enter");
  await expect(ring).toContainText("Everything is as it was.");
  await ring.getByRole("button", { name: "Once round the ring" }).click();
  await expect(ring).toContainText("All five tiles have moved.");
  await line.getByRole("button", { name: "Once round 0, 1, 2, 0" }).click();
  await expect(line).toContainText("Only a and b have changed places.");
  await expect(own).toContainText("60 of 120 orders. 2 classes.");
  await own.getByRole("button", { name: "two triangles" }).click();
  await expect(own).toContainText("4 of 24 orders. 6 classes.");
});

test("two rounds undone in the wrong order move three tiles", async ({ page }) => {
  await open(page, "/read/dev.comb.nets.wilson.undo-in-the-wrong-order");
  const [one, more] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  for (const name of ["left", "right", "left back", "right back"]) await one.getByRole("button", { name, exact: true }).click();
  await expect(one).toContainText("3 tiles out of place.");
  await more.getByRole("button", { name: "three on the common way" }).click();
  const [right, back, four] = ["right", "right back", "all four in this order"].map((name) => more.getByRole("button", { name, exact: true }));
  for (const b of [right, right, four, back, back, four]) await b.click();
  await expect(more).toContainText("7 tiles out of place.");
  await more.getByRole("button", { name: "the same once more" }).click();
  await expect(more).toContainText("3 tiles out of place.");
});

test("on the net with seven places three tiles decide about the others", async ({ page }) => {
  await open(page, "/read/dev.comb.nets.seven.the-net-that-refuses");
  const three = page.locator(".plate").nth(1);
  await expect(three).toContainText("lie on 4, 3 and 2");
  await three.getByRole("group", { name: "Where a goes" }).getByRole("button", { name: "0" }).click();
  await three.getByRole("group", { name: "Where b goes" }).getByRole("button", { name: "1" }).click();
  await expect(three).toContainText("lie on 4, 2 and 3");
});

test("numbers of a lens space: movements, families, squares", async ({ page }) => {
  await open(page, "/read/dev.top.lens.two-rings.glued-in-five-ways");
  const [skin, clock] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await skin.getByRole("button", { name: "Twist the ring" }).click();
  await expect(skin).toContainText("L(5, 7)");
  await skin.getByRole("slider", { name: "How often the line goes round the tyre" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowLeft");
  await expect(skin).toContainText("The line closes too early.");
  await clock.getByRole("button", { name: "q = 2" }).click();
  await expect(clock).toContainText("L(5, 2) is also L(5, 3).");
  await open(page, "/read/dev.top.lens.square.same-threads");
  const test = page.locator(".plate").first();
  await expect(test).toContainText("cannot be deformed into the space for q = 2 and 3");
  await test.getByRole("slider", { name: "The number p" }).focus();
  for (let i = 0; i < 2; i++) await page.keyboard.press("ArrowRight");
  await expect(test).toContainText("The squares exclude nothing here.");
});

test("a fifth decides about the round, and five zeros come at once", async ({ page }) => {
  await open(page, "/read/dev.top.lens.equivariant.zeros-in-fives");
  const [lift, zeros] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await lift.getByRole("slider", { name: "The angle after a fifth of the round" }).focus();
  await page.keyboard.press("ArrowUp");
  await expect(lift).toContainText("After the whole round: 6 turns.");
  await expect(zeros).toContainText("Once round 0.");
  await zeros.getByRole("slider", { name: "The number s" }).fill("50");
  await expect(zeros).toContainText("Five zeros lie on the rim");
  await zeros.getByRole("slider", { name: "The number s" }).fill("51");
  await expect(zeros).toContainText("6 times round 0.");
});
