import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const plate = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider, exact: true }) });
const pull = async (at: ReturnType<typeof plate>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name, exact: true }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("one proof, many spaces: a machine, a lens and an equation of the reader's own", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.banach.one-proof-many-spaces");
  const machine = plate(page, "Number of rounds");
  await machine.getByRole("button", { name: "nothing" }).click();
  await expect(machine).toContainText("A blank sheet stays blank.");
  await machine.getByRole("button", { name: "a cat" }).click();
  await pull(machine, "Frame 3", "ArrowDown", 8);
  await expect(machine).toContainText("the last picture lies on one straight line");
  const lens = plate(page, "The place on the photograph");
  await expect(lens).toContainText("It came from (0.6426, 0.4284).");
  await pull(lens, "The place on the photograph", "ArrowRight", 12);
  await expect(lens).toContainText("No point of the scene lands here.");
  const tents = plate(page, "Number of steps");
  await pull(tents, "The factor, in twentieths", "ArrowLeft", 5);
  await expect(tents).toContainText("No mountain, but one smooth arch.");
  await pull(tents, "The factor, in twentieths", "ArrowRight", 15);
  await expect(tents).toContainText("The theorem says nothing.");
});

test("what fixed points know: chairs, and two steps together", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.converse.what-fixed-points-know");
  const hall = plate(page, "The person at 0 goes to");
  await expect(hall).toContainText("The rule holds, and the person at 0 has not moved.");
  await hall.getByRole("button", { name: "chairs at 0, 1, 2, 3" }).click();
  await expect(hall).toContainText("The rule is broken.");
  await pull(hall, "The person at 2 goes to", "ArrowLeft");
  await pull(hall, "The person at 3 goes to", "ArrowLeft");
  await expect(hall).toContainText("The rule holds, and the person at 1 has not moved.");
  const two = plate(page, "The number before y");
  await expect(two).toContainText("One step is no contraction, but two together are.");
  await two.getByRole("button", { name: "back after two" }).click();
  await expect(two).toContainText("one step leaves all the points with x = 2y alone");
  await two.getByRole("button", { name: "back after four" }).click();
  await expect(two).toContainText("after four each point is back");
});

test("one future: a wrong film is corrected, and two films are compared", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.picard.one-future");
  const film = plate(page, "Number of corrections");
  await pull(film, "Number of corrections", "ArrowRight", 5);
  await expect(film).toContainText("After 6 corrections it misses the true film by 0.07");
  await film.getByRole("button", { name: /backward bucket/ }).click();
  await expect(film).toContainText("the bucket that waits until 0.5.");
  await pull(film, "Your film, point 1", "ArrowRight");
  await expect(film).toContainText("the bucket that fills at once");
  const two = plate(page, "The moment");
  await two.getByRole("button", { name: "tea, backwards" }).click();
  await expect(two).toContainText("The upper bound is reached.");
  await two.getByRole("button", { name: "the bucket that runs out" }).click();
  await pull(two, "The moment", "ArrowRight", 15);
  await expect(two).toContainText("Both buckets are empty");
});
