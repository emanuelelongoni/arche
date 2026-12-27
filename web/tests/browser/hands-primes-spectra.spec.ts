import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const read = (page: Page, id: string) => open(page, `/read/dev.ring.${id}`);
const plate = (page: Page, i: number) => page.locator(".plate").nth(i);
/** Presses an arrow key on a slider so many times. */
async function press(page: Page, at: ReturnType<typeof plate>, name: string, key: string, times = 1) {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await page.keyboard.press(key);
}

test("the reader's prime number goes from the table to the two squares", async ({ page }) => {
  await read(page, "gauss.worlds.three-tables");
  const [table, factor] = [plate(page, 0), plate(page, 1)];
  await expect(table).toContainText("(4 + 7i) · (4 + 6i) = 0.");
  await expect(factor).toContainText("13 = 3² + 2².");
  await press(page, factor, "The number c", "ArrowRight");
  await expect(factor).toContainText("3 gives nothing.");
  await press(page, table, "The prime number", "ArrowLeft");
  await expect(table).toContainText("4 + 7i has the inverse");
  await expect(factor).toContainText("11 stays prime");
  await press(page, table, "The prime number", "ArrowLeft", 4);
  await expect(table).toContainText("(1 + i)² = 0.");
});

test("the power ends at the mirror image or at the number itself", async ({ page }) => {
  await read(page, "gauss.power.mirror-by-seven");
  const board = plate(page, 0);
  await expect(board).toContainText("It ends at the mirror image.");
  await board.getByRole("button", { name: "modulo 5" }).click();
  await expect(board).toContainText("It comes back to itself.");
  await board.getByRole("button", { name: "modulo 2" }).click();
  await expect(board).toContainText("the theorem says nothing here");
});

test("a tile fits once it has one square of each class", async ({ page }) => {
  await read(page, "gauss.residues.crosses-on-a-board");
  const [number, tile] = [plate(page, 0), plate(page, 1)];
  await expect(number).toContainText("i has become 7, modulo 10.");
  await number.getByRole("button", { name: "2 + i", exact: true }).click();
  await expect(tile).toContainText("Your tile fits.");
  await tile.getByRole("button", { name: /^Square 1 \+ i,/ }).click();
  await expect(tile).toContainText("Two of your squares are equal.");
  await number.getByRole("button", { name: "2 + 2i", exact: true }).click();
  await expect(number).toContainText("i stays a new number.");
});

test("a ring with holes, one without, and one that is none", async ({ page }) => {
  await read(page, "quadratic.discs.fill-the-holes");
  const [divide, size] = [plate(page, 0), plate(page, 1)];
  await divide.getByRole("button", { name: "Go to the farthest point" }).click();
  await expect(divide).toContainText("Exactly on the edge");
  await divide.getByRole("button", { name: "with the middles" }).click();
  await expect(divide).toContainText("Distance 0.58");
  await press(page, divide, "The number n", "ArrowRight");
  await expect(size).toContainText("This is not a ring.");
  await press(page, divide, "The number n", "ArrowRight", 11);
  await expect(divide).toContainText("A hole.");
  await expect(size).toContainText("No size can work here");
});

test("a prime number in five forms and in the sixth", async ({ page }) => {
  await read(page, "quadratic.forms.root-to-factor");
  await expect(plate(page, 0)).toContainText("43 = 5² + 2·3².");
  await expect(plate(page, 1)).toContainText("There is a root, and still 43 does not have this form.");
  await press(page, plate(page, 0), "The prime number", "ArrowLeft");
  await expect(plate(page, 1)).toContainText("41 = 6² + 5·1².");
});

test("walking from stone to stone, and the lakes farther out", async ({ page }) => {
  await read(page, "gauss.holes.walk-to-infinity");
  const [walk, lake] = [plate(page, 0), plate(page, 1)];
  await walk.getByRole("button", { name: "Step to 2 + i", exact: true }).click();
  await expect(walk).toContainText("You are on 2 + i.");
  await walk.getByRole("button", { name: "steps up to 2", exact: true }).click();
  await walk.getByRole("button", { name: "Show the whole island" }).click();
  await expect(walk).toContainText("The island has 720 stones.");
  await lake.getByRole("button", { name: "beyond 100 + 100i" }).click();
  await expect(lake).toContainText("Around 115 + 110i the water reaches to");
});

test("the reader's own n in two rings, glued, and over each prime number", async ({ page }) => {
  await read(page, "spec.map.make-twelve-zero");
  await expect(plate(page, 0)).toContainText("2 and 5 go to ℤ/20.");
  await press(page, plate(page, 0), "The number n", "ArrowLeft", 19);
  await expect(plate(page, 0)).toContainText("Make 1 zero, and nothing is left.");
  await expect(plate(page, 1)).toContainText("Nothing is torn.");
  await plate(page, 2).getByRole("button", { name: "d = 4" }).click();
  await expect(plate(page, 2)).toContainText("They meet over 2.");
});

test("two copies that meet, and a pair with a partner", async ({ page }) => {
  await read(page, "spec.minimal.two-that-meet");
  await expect(plate(page, 0)).toContainText("The two copies meet over 2 and 3.");
  await expect(plate(page, 1)).toContainText("(0, 12) · (6, 0) = 0.");
  await press(page, plate(page, 0), "The number m", "ArrowLeft", 5);
  await expect(plate(page, 0)).toContainText("The two copies do not meet.");
  await press(page, plate(page, 1), "The first entry", "ArrowRight");
  await expect(plate(page, 1)).toContainText("(1, 3) has no partner.");
});

test("a line meets a curve over the prime divisors of a value", async ({ page }) => {
  await read(page, "spec.surface.where-curves-meet");
  await press(page, plate(page, 0), "The number a", "ArrowLeft");
  await expect(plate(page, 0)).toContainText("f(7) = 50 = 2 · 5²");
  await plate(page, 0).getByRole("button", { name: "X² − 4" }).click();
  await press(page, plate(page, 0), "The number a", "ArrowLeft", 5);
  await expect(plate(page, 0)).toContainText("infinitely many common points");
});

test("the arrow after one turn, the game, and a matrix with three ranks", async ({ page }) => {
  await read(page, "near.twist.one-for-all");
  await press(page, plate(page, 0), "The place on the circle", "ArrowRight", 20);
  await expect(plate(page, 0)).toContainText("The arrow points the other way.");
  await read(page, "near.complete.name-any-element");
  await expect(plate(page, 0)).toContainText("You say 4 + 2√−5. I say 1 + √−5.");
  await expect(plate(page, 1)).toContainText("Not yet");
  await press(page, plate(page, 1), "Your answer", "ArrowUp");
  await expect(plate(page, 1)).toContainText("You win.");
  await read(page, "near.idempotent.both-ranks");
  await expect(plate(page, 0)).toContainText("6 + 15T + 10T²");
  await plate(page, 0).getByRole("button", { name: "all equal" }).click();
  await expect(plate(page, 0)).toContainText("The rank is 1 everywhere.");
});
