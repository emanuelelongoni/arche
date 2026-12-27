import { expect, test, type Page } from "@playwright/test";

const plates = (page: Page, slider: string) => page.locator(".plate", { has: page.getByRole("slider", { name: slider }) });
/** Opens a reading and waits until its plates answer: a click that comes before React has taken over a plate is lost. */
const open = async (page: Page, id: string) => {
  await page.goto(`/read/dev.ana.${id}`);
  await page.waitForFunction(() => {
    const all = [...document.querySelectorAll(".plate")].map((p) => p.querySelector("button, [role=slider]"));
    return all.length > 0 && all.every((x) => x && Object.keys(x).some((k) => k.startsWith("__reactProps")));
  });
};
const pull = async (at: ReturnType<typeof plates>, name: string, key: string, times = 1) => {
  await at.getByRole("slider", { name }).focus();
  for (let i = 0; i < times; i++) await at.page().keyboard.press(key);
};

test("distances alone: two balls never overlap in part, and the reader's own walk goes on", async ({ page }) => {
  await open(page, "near.limits.distances-alone");
  const balls = plates(page, "Centre of ball 1");
  await expect(balls).toContainText("They have no number in common.");
  await pull(balls, "Centre of ball 2", "ArrowLeft");
  await expect(balls).toContainText("The first lies in the second.");
  await pull(balls, "Radius of ball 2", "ArrowLeft");
  await expect(balls).toContainText("The same ball. It has 5 in the middle, and 13 too.");
  const walk = plates(page, "Start");
  const pair = plates(page, "First number");
  await expect(walk).toContainText("it arrives nowhere");
  await pull(walk, "Multiply by", "ArrowLeft");
  await expect(walk).toContainText("Your walk does not settle.");
  await expect(pair).toContainText("It multiplies every usual distance by 3, but keeps every halving distance.");
  await pull(walk, "Multiply by", "ArrowLeft");
  await expect(walk).toContainText("Your walk settles, and it arrives at −1.");
  await pull(walk, "Start", "ArrowLeft");
  await expect(walk).toContainText("Your step leaves −1 alone.");
  await pull(pair, "Multiply by", "ArrowLeft", 2);
  await expect(walk).toContainText("Your step sends every number to 1.");
  await expect(pair).toContainText("Every distance becomes 0.");
});

test("nowhere to meet: no proposed evening is the last one", async ({ page }) => {
  await open(page, "near.nested.nowhere-to-meet");
  const p = plates(page, "The light begins");
  await expect(p).toHaveCount(2);
  await expect(p.nth(0)).toContainText("Yours is not the last evening.");
  await p.nth(0).getByRole("button", { name: "a switch" }).click();
  await expect(p.nth(0)).toContainText("no dimmer can draw it");
  await expect(p.nth(1)).toContainText("tend to 1.");
  await pull(p.nth(1), "The light begins", "ArrowRight", 3);
  await expect(p.nth(0)).toContainText("Yours is not bright until 3 minutes after eight. And it jumps.");
  await p.nth(1).getByRole("button", { name: "bright at eight" }).click();
  await expect(p.nth(1)).toContainText("Less than ½ cannot be had.");
});

test("the horizon: two wishes for one point, and a light that fits or does not", async ({ page }) => {
  await open(page, "near.completion.the-horizon");
  const wishes = plates(page, "The lamp k");
  await expect(wishes).toContainText("Both wish for the same point.");
  const second = wishes.getByRole("group", { name: "The second walk" });
  await second.getByRole("button", { name: "stay at 5" }).click();
  await expect(wishes).toContainText("They wish for two different points, at the distance 1⁄5.");
  await second.getByRole("button", { name: "1, 5, 1, 5, …" }).click();
  await expect(wishes).toContainText("The second walk does not settle");
  await pull(wishes, "The lamp k", "ArrowLeft", 4);
  await expect(wishes).toContainText("They wish for two different points, at the distance 1.");
  const lamps = page.locator(".plate", { has: page.locator(".road") });
  await expect(lamps).toContainText("Nothing fits the horizon.");
  await lamps.getByRole("button", { name: "all bright" }).click();
  await expect(lamps).toContainText("The horizon must be bright.");
  await lamps.getByRole("button", { name: "Lamp 3", exact: true }).click();
  await expect(lamps).toContainText("What you did with the first six changes nothing");
});

test("no dents: one shape in four parts", async ({ page }) => {
  await open(page, "near.unit-ball.no-dents");
  const p = plates(page, "Steps up and down");
  await expect(p).toHaveCount(4);
  await expect(p.nth(1)).toContainText("v + w = (3, 3) gets 3");
  await p.nth(0).getByRole("button", { name: "one diagonal" }).click();
  await expect(p.nth(1)).toContainText("A length. There is no dent.");
  await expect(p.nth(2)).toContainText("In the place of π you get 3.");
  await expect(p.nth(3)).toContainText("1⁄4 · (|x| + |y|) ≤ your length ≤ 1⁄2 · (|x| + |y|)");
  await pull(p.nth(0), "Steps along the rising diagonal", "ArrowLeft", 2);
  await pull(p.nth(0), "Steps up and down", "ArrowDown", 2);
  await expect(p.nth(0)).toContainText("All your steps lie on one line.");
  await expect(p.nth(3)).toContainText("Pull another tip out.");
});
