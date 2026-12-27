import { expect, test, type Page } from "@playwright/test";

const plates = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider }) });
/** The tools come each with its own piece of code, so wait until all have arrived. */
const open = (page: Page, id: string) => page.goto(`/read/${id}`, { waitUntil: "networkidle" });
const step = async (page: Page, plate: ReturnType<typeof plates>, slider: string, keys: string[]) => {
  await plate.getByRole("slider", { name: slider }).focus();
  for (const k of keys) await page.keyboard.press(k);
};

test("the reader's own list goes through the reading", async ({ page }) => {
  await open(page, "dev.lin.spaces.laws.adding-and-scaling");
  const first = page.getByRole("slider", { name: "The first number", exact: true });
  await first.focus();
  for (let i = 0; i < 3; i++) await page.keyboard.press("ArrowLeft");
  await expect(page.locator(".prose", { has: first })).toContainText("The seventh is 3, and the sum is 33 = 11 · 3.");
  const lists = plates(page, "The first number of your list");
  await lists.nth(0).getByRole("button", { name: "1, 2 and 2, 4" }).click();
  await expect(lists.nth(0)).toContainText("From these two you cannot build it.");
  await lists.nth(1).getByRole("button", { name: "19" }).click();
  await expect(lists.nth(1)).toContainText("Neither of the two is home yet.");
  await step(page, lists.nth(1), "How many terms are added", Array(8).fill("ArrowRight"));
  await expect(lists.nth(1)).toContainText("After 18 steps both are home");
});

test("lamps: two switches, three dials, and a network that is cut apart", async ({ page }) => {
  await open(page, "dev.lin.spaces.span.what-is-reached");
  const three = page.locator(".plate", { hasText: "Press the switches" });
  await three.getByRole("button", { name: "Switch between lamps 1 and 2" }).click();
  await three.getByRole("button", { name: "Switch between lamps 2 and 3" }).click();
  await expect(three).toContainText("Two switches together do what the third one does alone.");
  const dials = plates(page, "Dial between lamps 1 and 2");
  await step(page, dials, "Dial between lamps 1 and 2", ["ArrowRight"]);
  await step(page, dials, "Dial between lamps 1 and 3", ["ArrowRight"]);
  await step(page, dials, "Dial between lamps 2 and 3", ["ArrowLeft"]);
  await expect(dials).toContainText("One lamp at 1, and the others at 0.");
  const own = plates(page, "How many lamps");
  await expect(own).toContainText("Nobody can reach this.");
  await own.getByRole("button", { name: "Connection between lamp 1 and lamp 3" }).focus();
  await page.keyboard.press("Enter");
  await expect(own).toContainText("This can be reached.");
  await own.getByRole("button", { name: "Lamp 1", exact: true }).click();
  await expect(own).toContainText("All dark: that is where you begin.");
});

test("a pond that runs dry, and a clock without a solution", async ({ page }) => {
  await open(page, "dev.lin.spaces.solutions.one-and-all");
  const pond = plates(page, "Fish today");
  await step(page, pond.nth(0), "Fish today", Array(4).fill("ArrowLeft"));
  await expect(pond.nth(0)).toContainText("After 7 years the pond is empty.");
  await step(page, pond.nth(1), "The first solution begins with", Array(2).fill("ArrowRight"));
  await expect(pond.nth(1)).toContainText("Your list is the other one minus 3 · 2ⁿ.");
  const clock = plates(page, "Hours on the clock");
  await clock.getByRole("button", { name: "4x = 6" }).click();
  await expect(clock).toContainText("No solution.");
});

test("the direction in which the reader looks decides what can be measured", async ({ page }) => {
  await open(page, "dev.lin.spaces.quotient.make-it-zero");
  const cube = plates(page, "Direction of sight, number 1");
  await cube.nth(0).getByRole("button", { name: "across one face" }).click();
  await expect(cube.nth(0)).toContainText("You see 6 corners.");
  await expect(cube.nth(1)).toContainText("This makes sense in the picture.");
  await cube.nth(1).getByRole("button", { name: "x + y + z" }).click();
  await expect(cube.nth(1)).toContainText("At (1, 1, 0) it gives 2, and not 0.");
});

test("a family of the reader's own, and four values of their own", async ({ page }) => {
  await open(page, "dev.lin.bases.basis.one-name");
  const family = plates(page, "Size of the family");
  await step(page, family.nth(0), "The vector b2", ["ArrowUp", "ArrowUp"]);
  await expect(family.nth(0)).toContainText("This v has no name.");
  await family.nth(0).getByRole("button", { name: "three" }).click();
  await expect(family.nth(1)).toContainText("can be reached from the others.");
  const table = plates(page, "The value at 0");
  await table.getByRole("button", { name: "squares" }).click();
  await expect(table).toContainText("328 350");
});

test("a vector that goes to the front pushes another one out", async ({ page }) => {
  await open(page, "dev.lin.bases.existence.always-a-basis");
  const list = page.locator(".plate", { has: page.locator(".news") });
  await list.getByRole("button", { name: "Put it in front" }).click();
  await expect(list).toContainText("3 kept, 3 left out.");
  await list.getByRole("button", { name: "(1, 1, 2) to the front" }).click();
  await expect(list.locator("li").first()).toContainText("new, and kept");
});

test("the net follows two vectors, and falls together", async ({ page }) => {
  await open(page, "dev.lin.bases.maps.any-values");
  const net = plates(page, "Where (1, 0) goes");
  await net.nth(0).getByRole("button", { name: "both on one line" }).click();
  await expect(net.nth(1)).toContainText("Dependent, and they reach only a line.");
  const values = page.locator(".plate", { hasText: "Demand values" });
  await expect(values).toContainText("There is no such map.");
  await step(page, values, "The value at vector 3", ["ArrowLeft"]);
  await expect(values).toContainText("There is exactly one such map.");
});

test("a basis that suits the mirror", async ({ page }) => {
  await open(page, "dev.lin.bases.matrix.two-tables");
  const map = plates(page, "The basis vector b1");
  await step(page, map.nth(0), "The basis vector b1", ["ArrowLeft", "ArrowUp"]);
  await step(page, map.nth(0), "The basis vector b2", ["ArrowRight", "ArrowRight", "ArrowDown", "ArrowDown"]);
  await expect(map.nth(0)).toContainText("your basis suits this map");
  await map.nth(0).getByRole("button", { name: "a quarter turn" }).click();
  await expect(map.nth(1)).toContainText("−1 times the identity matrix");
});
