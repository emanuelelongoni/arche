import { expect, test, type Page } from "@playwright/test";
import { open as see } from "./plates";

const plates = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider }) });
const open = (page: Page, id: string) => see(page, `/read/${id}`);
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

test("points of the reader's own: exactly one polynomial, many, or none", async ({ page }) => {
  await open(page, "dev.lin.dimension.equal.two-for-one");
  const plate = plates(page, "How many places");
  await expect(plate).toContainText("There is exactly one.");
  await plate.getByRole("button", { name: "four places" }).click();
  await expect(plate).toContainText("There are many.");
  await plate.getByRole("button", { name: "six that fit" }).click();
  await expect(plate).toContainText("There is one, by luck.");
  await step(page, plate, "The value at 5", ["ArrowDown"]);
  await expect(plate).toContainText("There is none.");
  const map = plates(page, "How many numbers");
  await map.getByRole("button", { name: "two alike" }).click();
  await expect(map).toContainText("2 lost, 1 arrives");
});

test("newcomers take the chairs, and the fourth finds none", async ({ page }) => {
  await open(page, "dev.lin.dimension.size.changing-places");
  const plate = page.locator(".plate", { hasText: "Touch a chair" });
  await plate.getByRole("button", { name: "Chair 1: can stand up" }).click();
  await plate.getByRole("button", { name: "Chair 2: can stand up" }).click();
  await plate.getByRole("button", { name: "Chair 3: can stand up" }).click();
  await expect(plate).toContainText("Newcomer number 4");
  await expect(plate).toContainText("No chair is open");
  await expect(plate).toContainText("All three chairs are taken by newcomers.");
  await plate.getByRole("button", { name: "Begin again" }).click();
  await expect(plate).toContainText("Two chairs are open.");
});

test("two subspaces are forced to share, and three break the rule", async ({ page }) => {
  await open(page, "dev.lin.dimension.meeting.forced-to-share");
  const plate = plates(page, "Dimension of the space");
  await expect(plate).toContainText("They must share at least dimension 4.");
  await step(page, plate, "Dimension of U", ["ArrowLeft", "ArrowLeft"]);
  await expect(plate).toContainText("They must share at least dimension 2.");
  const three = plates(page, "W, number 3");
  await expect(three).toContainText("The rule is wrong here.");
  await step(page, three, "W, number 3", ["ArrowRight"]);
  await expect(three).toContainText("This time the rule is right.");
});

test("equations: what holds, who is found out, and what follows", async ({ page }) => {
  await open(page, "dev.lin.dual.annihilator.equations-of-a-subspace");
  const [holds, out, follows] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1), page.locator(".plate").nth(2)];
  await step(page, holds, "How many vectors", ["ArrowRight"]);
  await expect(holds).toContainText("Only 0 = 0.");
  // The same vectors stand in the second one.
  await expect(out).toContainText("Yes, it is a combination.");
  await follows.getByRole("button", { name: "1, 2, 3" }).click();
  await expect(follows).toContainText("No, it does not follow.");
});

test("three heights know the area, and two of them only by luck", async ({ page }) => {
  await open(page, "dev.lin.dual.basis.three-heights");
  const plate = plates(page, "Height number 1");
  await plate.getByRole("button", { name: "two at one place" }).click();
  await expect(plate).toContainText("Here there is no rule.");
  await plate.getByRole("button", { name: "a lucky pair" }).click();
  await expect(plate).toContainText("Only two places, and still a rule.");
  const lines = plates(page, "The basis vector b1");
  await lines.getByRole("button", { name: "on one line" }).click();
  await expect(lines).toContainText("This is no basis.");
});

test("lamps with neighbours, a bakery, and a basket in other units", async ({ page }) => {
  await open(page, "dev.lin.dual.transpose.all-lamps-on");
  const nine = page.locator(".plate").first();
  for (const n of [1, 3, 5, 7, 9]) await nine.getByRole("button", { name: `Button ${n}` }).click();
  await expect(nine).toContainText("All nine are lit.");
  const bakery = plates(page, "Order: loaf");
  await step(page, bakery, "Order: loaf", ["ArrowRight"]);
  await expect(bakery).toContainText("The order costs 20, on both ways.");
  const hall = plates(page, "How many lamps");
  await hall.getByRole("button", { name: "a ring of six" }).click();
  await expect(hall).toContainText("All of them can be lit.");
  await hall.getByRole("button", { name: "Lamp 1", exact: true }).click();
  await expect(hall).toContainText("Nobody can reach this pattern.");
  await open(page, "dev.lin.dual.second.baskets-and-prices");
  const copy = plates(page, "Kilograms of flour");
  await copy.getByRole("group", { name: "Unit for flour" }).getByRole("button", { name: "gram", exact: true }).click();
  await expect(copy).toContainText("1\u202f000\u202f000 times as high for flour and the same for sugar");
});

test("a formula or two cases that look alike, and machines that reach an order or not", async ({ page }) => {
  await open(page, "dev.lin.rank.factor.from-what-you-know");
  const told = plates(page, "Asked, number at x");
  await expect(told).toContainText("There is a formula.");
  await told.getByRole("button", { name: "x + y + z" }).click();
  await expect(told).toContainText("(1, −1, 1)");
  const made = plates(page, "Machine 1, number 1");
  await step(page, made, "Machine 3, number 1", ["ArrowLeft"]);
  await expect(made).toContainText("It cannot be made.");
});

test("square parts of a matrix, and steps that keep the rank", async ({ page }) => {
  await open(page, "dev.lin.rank.minors.root-in-the-answer");
  const parts = plates(page, "Row 1, column 1");
  await expect(parts).toContainText("This alone says nothing.");
  await parts.getByRole("button", { name: "row 2" }).click();
  await expect(parts).toContainText("This part is not square.");
  await parts.getByRole("button", { name: "row 3" }).click();
  await expect(parts).toContainText("So the rank is at least 2.");
  await open(page, "dev.lin.rank.normal.sixteen-matrices");
  const coins = page.locator(".plate", { hasText: "Take steps" });
  await coins.getByRole("button", { name: "exchange rows 1 and 2" }).click();
  await coins.getByRole("button", { name: "add row 1 to row 2" }).click();
  await coins.getByRole("button", { name: "add column 1 to column 2" }).click();
  await expect(coins).toContainText("This is the simplest one of its class");
  await coins.getByRole("button", { name: "Row 2, column 2: 1" }).click();
  await expect(coins).toContainText("Rank 1.");
});

test("the number of solutions, over the rational numbers and with remainders", async ({ page }) => {
  await open(page, "dev.lin.systems.how-many-solutions");
  const own = plates(page, "Right side 3");
  await step(page, own.nth(0), "Right side 3", ["ArrowRight"]);
  await expect(own.nth(0)).toContainText("Take the first + the second − the third. On the left everything cancels, and it says 0 = −1.");
  await own.nth(1).getByRole("button", { name: "by 3" }).click();
  await expect(own.nth(1)).toContainText("Of the 27 right sides, 9 have solutions, and each of these has 3.");
});

test("a table that cannot be, and three lines without a common point", async ({ page }) => {
  await open(page, "dev.lin.systems.obstruction.no-solution");
  const table = plates(page, "Sum of row 1");
  await expect(table).toContainText("There is no such table.");
  await step(page, table, "Sum of row 3", ["ArrowRight"]);
  await expect(table).toContainText("Both ask for 10.");
  const lines = plates(page, "Equation 1, right side");
  await lines.getByRole("button", { name: "4, 0, 8" }).click();
  await expect(lines).toContainText("It is (2, 2).");
});

test("two factors, or another order of the rows", async ({ page }) => {
  await open(page, "dev.lin.pivot.lu.factorisation");
  const own = plates(page, "Row 1, column 1");
  await own.getByRole("button", { name: "a pivot turns 0" }).click();
  await expect(own).toContainText("It stops at the second pivot: it is 0.");
  const orders = page.locator(".plate", { hasText: "Your matrix is still here" });
  await expect(orders).toContainText("4 of the 6 orders work");
  await orders.getByRole("button", { name: "1, 3, 2" }).click();
  await expect(orders).toContainText("Here are the two factors.");
});

test("own steps on two rows end at the reduced matrix", async ({ page }) => {
  await open(page, "dev.lin.pivot.unique.same-form");
  const road = plates(page, "Row 1, column 1");
  await road.getByRole("button", { name: "a gap" }).click();
  await step(page, road, "The number, above", ["ArrowRight"]);
  await road.getByRole("button", { name: /row 1 to row 2/ }).click();
  await expect(road).toContainText("1 step so far");
  await step(page, road, "The number, above", ["ArrowLeft"]);
  await road.getByRole("button", { name: /row 2 to row 1/ }).click();
  await expect(road).toContainText("You are there, after 2 steps.");
  const own = plates(page, "Times the first row");
  await expect(own).toContainText("It begins at place 3.");
});
