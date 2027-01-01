import { expect, test } from "@playwright/test";
import { open } from "./plates";

const read = (id: string) => `/read/dev.set.${id}`;

test("whoever writes the other sign on the diagonal wins the game with rows", async ({ page }) => {
  await open(page, read("match.missing-set.never-on-the-list"));
  const plate = page.locator(".plate").first();
  for (let i = 0; i < 6; i++) {
    const sign = await plate.locator(".rowgame [role=row]").nth(i).locator("b").nth(i).innerText();
    await plate.getByRole("button", { name: sign === "0" ? "Write 1" : "Write 0" }).click();
  }
  await expect(plate).toContainText("You win.");
  await plate.getByRole("button", { name: "Play again" }).click();
  await expect(plate).toContainText("Round 1");
});

test("whoever writes the six rows never catches the page", async ({ page }) => {
  await open(page, read("match.missing-set.never-on-the-list"));
  const plate = page.locator(".plate").first();
  await plate.getByRole("button", { name: "you write the six rows" }).click();
  await plate.getByRole("button", { name: /^Sign 1 of your row 1: 0/ }).click();
  for (let i = 0; i < 6; i++) await plate.getByRole("button", { name: "Hand in the row" }).click();
  await expect(plate).toContainText("My row is none of yours.");
  await expect(plate.locator(".rowgame__own b").first()).toHaveText("0");
});

test("a clash is moved on by each repair until it reaches the edge", async ({ page }) => {
  await open(page, read("match.two-parts.disc-and-square"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Two numbers go to 1.");
  await plate.getByRole("button", { name: "2 uses f" }).click();
  await expect(plate).toContainText("Two numbers go to 3.");
  for (const n of [4, 6]) await plate.getByRole("button", { name: `${n} uses f` }).click();
  await expect(plate).toContainText("The clash has reached the edge.");
});

test("two figures of one's own are cut anew", async ({ page }) => {
  await open(page, read("match.two-parts.disc-and-square"));
  const plate = page.locator(".plate", { has: page.getByRole("group", { name: "The left figure" }) });
  await expect(plate).toContainText("A square and a star, each in two parts.");
  await plate.getByRole("group", { name: "The right figure" }).getByRole("button", { name: "square" }).click();
  await expect(plate).toContainText("The same figure twice.");
});

test("a small square across a line of the board is torn into parts", async ({ page }) => {
  await open(page, read("size.continuum.weaving-two-decimals"));
  const plate = page.locator(".plate").first();
  await expect(plate.locator(".weave__both")).toHaveText("0.310402");
  await plate.getByRole("slider", { name: "The point of the square" }).focus();
  for (let i = 0; i < 5; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("lies in one of the hundred fields");
  await expect(plate.locator(".weave__both")).toHaveText("0.315402");
  // The mark of the segment leads back into the square: a hundredth more is one field higher, or the foot of the next column.
  await plate.getByRole("slider", { name: "The mark on the segment" }).focus();
  for (let i = 0; i < 8; i++) await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("39 of 100 fields");
  await page.keyboard.press("ArrowRight");
  await expect(plate.locator(".weave__both")).toHaveText("0.400000");
  await expect(plate.locator(".weave__digits")).toContainText("x = 0.400");
});

test("the walkers are equally high before they have changed places", async ({ page }) => {
  await open(page, read("size.continuum.weaving-two-decimals"));
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The first walker" }) });
  const walk = async (name: string, key: string, times: number) => {
    await plate.getByRole("slider", { name }).focus();
    for (let i = 0; i < times; i++) await page.keyboard.press(key);
  };
  await walk("The first walker", "ArrowRight", 25);
  await expect(plate).toContainText("They have been equally high.");
  await walk("The second walker", "ArrowLeft", 25);
  await expect(plate).toContainText("They have changed places.");
  await plate.getByRole("button", { name: "Begin again" }).click();
  await expect(plate).toContainText("Let the two walkers change places.");
});

test("a club is led through another number of the tree", async ({ page }) => {
  await open(page, read("size.almost-disjoint.room-for-one-more-club"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("They have the members 1 and 2 in common");
  await plate.getByRole("button", { name: "Lead the first club through 21" }).click();
  await expect(plate).toContainText("They have the members 1, 2, 5 and 10 in common");
});

test("whatever the six write, one word is left out", async ({ page }) => {
  await open(page, read("size.konig-sum.tower-of-sets"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("Nobody has b e w.");
  await plate.getByRole("button", { name: /^Element 1, column 1: a/ }).click();
  await expect(plate).toContainText("Nobody has a e w.");
});

test("the sum goes to the sum", async ({ page }) => {
  await open(page, read("size.square.blind-to-the-plane"));
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("−½ + 1½√2");
  await plate.getByRole("slider", { name: "The point p" }).focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate).toContainText("1½√2 = 2.121");
});
