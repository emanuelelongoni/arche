import { expect, test, type Locator } from "@playwright/test";
import { open } from "./plates";

const press = async (at: Locator, key: string, times: number) => {
  await at.focus();
  for (let i = 0; i < times; i++) await at.press(key);
};

test("a river that is too fast for the table, and one that is not", async ({ page }) => {
  await open(page, "/read/dev.ana.grid.reach.news-too-late");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Columns in each step" }) }).first();
  await press(plate.getByRole("slider", { name: "Columns in each step" }), "ArrowRight", 5);
  await expect(plate).toContainText("The table does not hear what is coming.");
  await press(plate.getByRole("slider", { name: "Columns in each step" }), "ArrowLeft", 4);
  await expect(plate).toContainText("Handed on, and exact.");
});

test("a wave that grows, and a rule under which none does", async ({ page }) => {
  await open(page, "/read/dev.ana.grid.lax.wave-nobody-put-in");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Angle from column to column" }) });
  await expect(plate).toContainText("This wave grows.");
  await plate.getByRole("button", { name: "Asks the left" }).click();
  await expect(plate).toContainText("none grows.");
});

test("a rod with a step that is too long, and one that asks the new neighbours", async ({ page }) => {
  await open(page, "/read/dev.ana.grid.heat.forty-steps-saved");
  const rods = page.locator(".plate", { has: page.getByRole("slider", { name: "The number s" }) });
  await press(rods.first().getByRole("slider", { name: "The number s" }), "ArrowRight", 10);
  await expect(rods.first()).toContainText("Nonsense.");
  await expect(rods.last()).toContainText("No place is hotter or colder than all were before.");
  await rods.last().getByRole("button", { name: "Half and half" }).click();
  await expect(rods.last()).toContainText("Colder than anything was before.");
});

test("a camera that takes a wave for another one", async ({ page }) => {
  await open(page, "/read/dev.ana.grid.waves.backward-wheel");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Number of the wave" }) });
  await expect(plate).toContainText("Taken for sin x.");
  await press(plate.getByRole("slider", { name: "Number of the wave" }), "ArrowLeft", 1);
  await expect(plate).toContainText("The grid sees nothing at all.");
});

test("a front that ripples, one that only falls, and one that looks first", async ({ page }) => {
  await open(page, "/read/dev.ana.grid.fronts.nothing-left-to-average");
  const spread = page.getByRole("slider", { name: "Spread of the weights" });
  const own = page.locator(".plate", { has: spread });
  await expect(own).toContainText("where at most 1 is possible.");
  await press(spread, "ArrowRight", 20);
  await expect(own).toContainText("The front only falls.");
  await expect(own).toContainText("The spread is 0.25 in each step.");
  const three = page.locator(".plate", { has: page.getByRole("button", { name: "Looks first" }) });
  await expect(three).toContainText("Up to 1.20");
  await three.getByRole("button", { name: "Looks first" }).click();
  await expect(three).toContainText("The front only falls.");
  await expect(three).toContainText("4 values lie");
});

test("a corner of the string can be moved, and stays on it", async ({ page }) => {
  await open(page, "/read/dev.ana.pieces.best.rope-with-one-corner");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "Number of corners" }) });
  await press(plate.getByRole("slider", { name: "Corner 1" }), "ArrowRight", 3);
  await expect(plate).toContainText("on the string.");
  const current = page.locator(".plate", { has: page.getByRole("slider", { name: "The spreading" }) });
  await press(current.getByRole("slider", { name: "Number of pieces" }), "ArrowRight", 52);
  await expect(current).toContainText("No zigzag.");
});

test("a flat triangle is dangerous, and a thin one is not", async ({ page }) => {
  await open(page, "/read/dev.ana.pieces.mesh.paper-lantern");
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "How often it is halved" }) });
  const kinds = plate.getByRole("group", { name: "Triangles to begin with" }).getByRole("button");
  const seen: string[] = [];
  for (const k of await kinds.all()) {
    await k.click();
    seen.push((await plate.locator(".big").textContent()) ?? "");
  }
  expect(seen).toContain("Nearly flat, and dangerous.");
  expect(seen).toContain("Thin, and harmless.");
});

test("a finger on the string: exact at a corner, wrong between two", async ({ page }) => {
  await open(page, "/read/dev.ana.pieces.question.too-stiff");
  const finger = page.getByRole("slider", { name: "Your finger" });
  const plate = page.locator(".plate", { has: finger });
  await expect(plate).toContainText("The answer is wrong by 0.0139.");
  await press(finger, "ArrowRight", 16);
  await expect(plate).toContainText("The answer is exact.");
});
