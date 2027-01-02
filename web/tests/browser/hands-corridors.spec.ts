import { expect, test } from "@playwright/test";
import { open } from "./plates";

const READING = "/read/dev.comb.corridors.long.the-second-round";

test("the walk leads through ten doors to a second round trip, and back", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { hasText: "One door further" }).first();
  await expect(plate.locator(".big")).toHaveText("This is the round trip that is given.");
  await expect(plate.getByRole("button", { name: "The door back" })).toHaveCount(0);
  await plate.getByRole("button", { name: "The door further on" }).click();
  await expect(plate.locator(".big")).toHaveText("You have gone through one door.");
  await plate.getByRole("button", { name: "The door further on" }).focus();
  await page.keyboard.press("Enter");
  await expect(plate.locator(".big")).toHaveText("You have gone through 2 doors.");
  await plate.getByRole("button", { name: "The door back" }).click();
  await expect(plate.locator(".big")).toHaveText("You have gone through one door.");
  await plate.getByRole("button", { name: "Walk to the end" }).click();
  await expect(plate.locator(".big")).toHaveText("This is a second round trip, after 10 doors.");
  await plate.getByRole("button", { name: "a cube" }).click();
  await plate.getByRole("button", { name: "Walk to the end" }).click();
  await expect(plate.locator(".big")).toHaveText("This is a second round trip, after 2 doors.");
});

test("in nets within nets the innermost piece is visited again and again", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("slider", { name: "The room" }) }).first();
  await expect(plate).toContainText("comes into the innermost piece 3 times");
  await plate.getByRole("button", { name: "28 towns" }).click();
  await expect(plate).toContainText("comes into the innermost piece 26 times");
  await plate.getByRole("slider").focus();
  await page.keyboard.press("ArrowRight");
  await expect(plate.locator(".big")).toHaveText("You have gone through one door.");
  await plate.getByRole("button", { name: "Walk to the end" }).click();
  await expect(plate.locator(".big")).toHaveText("This is a second round trip, after 275 doors.");
});

test("the reader finds a second round trip by hand, and meets the first one and a dead end on the way", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate").first();
  const go = async (towns: number[]) => {
    for (const t of towns) await plate.getByRole("button", { name: `On to town ${t}`, exact: true }).click();
  };
  await expect(plate.locator(".big")).toHaveText("8 towns are still to be visited.");
  await go([3, 4, 5, 6, 7, 8, 9, 10]);
  await expect(plate.locator(".big")).toHaveText("This is the trip you had.");
  await plate.getByRole("button", { name: "Back to town 2", exact: true }).click();
  await go([7, 8, 5, 6, 4, 3, 10, 9]);
  await expect(plate.locator(".big")).toHaveText("A second round trip!");
  await plate.getByRole("button", { name: "Begin again" }).click();
  await go([3, 10, 9, 8, 5, 6, 7]);
  await expect(plate.locator(".big")).toHaveText("A dead end.");
});

test("a round trip that is turned round begins a much shorter walk", async ({ page }) => {
  await open(page, READING);
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Turn this trip round" }) });
  const turn = plate.getByRole("button", { name: "Turn this trip round" });
  await plate.getByRole("button", { name: "One door further" }).click();
  await expect(turn).toBeDisabled();
  for (const doors of [34, 7, 24]) {
    await plate.getByRole("button", { name: "Walk to the end" }).click();
    await expect(plate.locator(".big")).toHaveText(`This is another round trip, after ${doors} doors.`);
    await turn.click();
    await expect(plate.locator(".big")).toHaveText("This is that round trip, begun the other way round.");
  }
  await expect(plate).toContainText("Doors of the walks before: 34, 7, 24.");
});
