import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const press = async (page: Page, at: Locator, key: string, n: number) => {
  await at.focus();
  for (let i = 0; i < n; i++) await page.keyboard.press(key);
};

test("a disc is kept off one thin set after the other", async ({ page }) => {
  await open(page, "/read/dev.top.most.baire.keep-some-room");
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("still meets set number 1");
  await expect(plate.getByRole("button", { name: "Keep this disc" })).toBeDisabled();
  await press(page, plate.getByRole("slider", { name: /^The radius/ }), "ArrowLeft", 30);
  await expect(plate).toContainText("This disc is off set number 1.");
  await plate.getByRole("button", { name: "Keep this disc" }).click();
  await expect(plate).toContainText("Whatever happens from now on, your point is off the first set.");
});

test("the share of heads never settles, and the umbrellas shrink", async ({ page }) => {
  await open(page, "/read/dev.top.most.two-mosts.halving-the-umbrellas");
  const [game, line] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await game.getByRole("button", { name: "Now I write" }).click();
  await expect(game).toContainText("I have written 49,000 heads. Now the share is 99 in a hundred.");
  await game.getByRole("button", { name: "Bring it back to one half" }).click();
  await expect(game).toContainText("Now the share is 1 in a hundred.");
  for (let i = 0; i < 4; i++) await game.getByRole("button", { name: /^Bring it back and hold it/ }).click();
  await expect(game).toContainText("No finite part that you write can bind me.");
  await game.getByRole("button", { name: "Begin again" }).click();
  await expect(game).toContainText("1000 results, half of them heads");
  await expect(line).toContainText("under the umbrella of 1/3");
  await expect(line).toContainText("umbrella of its own as well, far down the list");
  await press(page, line.getByRole("slider", { name: "How often the umbrellas have been halved" }), "ArrowRight", 4);
  await expect(line).toContainText("under the umbrella of 17/50, the 762nd on the list");
  await line.getByRole("button", { name: "one third" }).click();
  await expect(line).toContainText("It is this fraction itself");
});

test("a sequence that runs into a hole does not come together any more", async ({ page }) => {
  await open(page, "/read/dev.top.metrisation.polish.walls-at-the-holes");
  const [wall, holes] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(wall).toContainText("The new distance is 2.250.");
  await wall.getByRole("button", { name: "Halve both numbers" }).click();
  await expect(wall).toContainText("Along the line 0.125, up the wall 4.000.");
  await press(page, wall.getByRole("slider", { name: "The first point" }), "Home", 1);
  await expect(wall).not.toContainText("NaN");
  await press(page, holes.getByRole("slider", { name: "The step of the sequence" }), "ArrowRight", 24);
  await expect(holes).toContainText("adds its full share at every step, 1 part in 8");
  await holes.getByRole("button", { name: "the root of one half" }).click();
  await expect(holes).toContainText("Each single wall becomes quiet");
});

test("every tool of these readings bears its ends", async ({ page }) => {
  test.slow();
  for (const id of ["dev.top.most.one-bound.hair-wide-targets", "dev.top.most.pointwise-limit.with-more-patience", "dev.top.most.vanishing-derivative.name-a-point", "dev.ana.second-proofs.nowhere.one-more-wish"]) {
    await open(page, `/read/${id}`);
    for (const plate of await page.locator(".plate").all())
      for (const slider of await plate.getByRole("slider").all())
        for (const key of ["Home", "End"]) {
          await press(page, slider, key, 1);
          await expect(plate).not.toContainText(/NaN|Infinity|undefined/);
          for (const d of await plate.locator("svg path").evaluateAll((all) => all.map((p) => p.getAttribute("d") ?? ""))) expect(d).not.toMatch(/NaN|Infinity/);
        }
  }
});

test("the arm finds its target, and a path is highest where it only touches", async ({ page }) => {
  await open(page, "/read/dev.ana.contract.inverse-function.arm-on-a-table");
  const arm = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The target" }) });
  await expect(arm).toContainText("The hand is off by");
  for (let i = 0; i < 30; i++) {
    if (await arm.getByText("The hand is there.").count()) break;
    await arm.getByRole("button", { name: /^Correct/ }).first().click();
  }
  await expect(arm).toContainText("The hand is there.");

  await open(page, "/read/dev.ana.contract.implicit-function.where-the-line-crosses");
  const curve = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The point on the curve" }) });
  await expect(curve).toContainText("Here one can solve for y, and also for x.");
  await curve.getByRole("button", { name: "the loop" }).click();
  await press(page, curve.getByRole("slider", { name: "The point on the curve" }), "ArrowLeft", 10);
  await expect(curve).toContainText("The ground is level here.");

  await open(page, "/read/dev.ana.contract.lagrange.path-touches-the-line");
  const map = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The walker on the path" }) });
  await expect(map).toContainText("The path crosses your contour line at an angle of");
});

test("a hollow without a lowest rim, a well for three villages, and water over an island", async ({ page }) => {
  await open(page, "/read/dev.ana.linearise.convex-test.one-hollow");
  const way = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "How far you walk along the line" }) });
  await expect(way).toContainText("The highest place on your way: 3.11.");
  await press(page, way.getByRole("slider"), "ArrowRight", 9);
  await expect(way).toContainText("The highest place on your way: 1.12.");
  const well = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The well" }) });
  await well.getByRole("button", { name: "Show me the best place" }).click();
  await expect(well).toContainText("No place is better.");

  await open(page, "/read/dev.top.morse.heights.seven-summits");
  const land = page.locator(".plate").filter({ has: page.getByRole("button", { name: "Flood it all" }) });
  await land.getByRole("button", { name: "Flood it all" }).click();
  await expect(land).toContainText("37 − 105 + 70 = 2");
  await land.getByRole("button", { name: "a ring" }).click();
  await land.getByRole("button", { name: "Flood it all" }).click();
  await expect(land).toContainText("36 − 108 + 72 = 0");
  const one = page.locator(".plate").filter({ has: page.getByRole("button", { name: /^Neighbour 1/ }) });
  await one.getByRole("button", { name: /^Neighbour 1/ }).click();
  await expect(one).toContainText("An ordinary place.");
  await one.getByRole("button", { name: /^Neighbour 7/ }).press("Enter");
  await expect(one).toContainText("A pass.");

  await open(page, "/read/dev.ana.linearise.level-point.every-line-goes-up");
  const line = page.locator(".plate").first();
  await line.getByRole("button", { name: "I have answered. Show me the map" }).click();
  await expect(line).toContainText("In the shaded region the ground is lower than where you stand.");
});

test("dust, discs, coins and a staircase", async ({ page }) => {
  await open(page, "/read/dev.ana.lebesgue.differentiation.grain-of-dust");
  const glass = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The strength of the glass" }) });
  await expect(glass).toContainText("36.1 percent of what you see is dust.");
  await glass.getByRole("button", { name: "a grain at the edge of a gap" }).click();
  await press(page, glass.getByRole("slider"), "ArrowRight", 12);
  await expect(glass).toContainText("50.0 percent of what you see is dust.");
  const discs = page.locator(".plate").filter({ has: page.getByRole("button", { name: "Take the largest" }) });
  for (let i = 0; i < 16; i++) {
    if (await discs.getByRole("button", { name: "Take the largest" }).isDisabled()) break;
    await discs.getByRole("button", { name: "Take the largest" }).click();
  }
  await expect(discs).toContainText("discs are chosen, and they are disjoint.");

  await open(page, "/read/dev.ana.density.decomposition.one-of-two-coins");
  const split = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The mass of mu" }) });
  await expect(split).toContainText("Of the 16 units of ν, 12 have a density and 4 sit where μ has nothing.");
  await press(page, split.getByRole("slider", { name: "The mass of mu" }), "ArrowRight", 1);
  await expect(split).toContainText("All 16 units of ν have a density for μ.");

  await open(page, "/read/dev.ana.lebesgue.absolutely-continuous.level-staircase");
  const stairs = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The place on the staircase" }) });
  await expect(stairs).toContainText("The height is 0.00101 in base two.");
  await press(page, stairs.getByRole("slider", { name: "The place on the staircase" }), "ArrowRight", 1);
  await expect(stairs).toContainText("Your place is 0.00210 in base three.");

  await open(page, "/read/dev.ana.lebesgue.change-of-variables.crowded-field");
  const field = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The power" }) });
  await press(page, field.getByRole("slider"), "ArrowLeft", 5);
  await expect(field).toContainText("The field is filled evenly.");
});

test("a way round a hole, a planimeter, a planet and a pulse", async ({ page }) => {
  await open(page, "/read/dev.ana.flux.work.wind-owes-nothing");
  const ways = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The middle of the way" }) });
  await expect(ways).toContainText("Both are the same.");
  await ways.getByRole("button", { name: "a whirl round a hole" }).click();
  await expect(ways).toContainText("The difference is one full turn");

  await open(page, "/read/dev.ana.flux.region.wheel-that-knows");
  const lake = page.locator(".plate").filter({ has: page.getByRole("button", { name: "Once round" }) });
  await lake.getByRole("button", { name: "Once round" }).click();
  const [arm, area] = (await lake.locator(".duo__say").innerText()).match(/\d\.\d{3}/g)!;
  expect(arm).toBe(area);
  const cells = page.locator(".plate").filter({ has: page.getByRole("button", { name: "All cells" }) });
  await cells.getByRole("button", { name: /^Cell 7,/ }).press("Enter");
  await expect(cells).toContainText("6 sides count. 1 inner side has cancelled.");

  await open(page, "/read/dev.ana.flux.shell.far-stones");
  const planet = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "How dense the core is" }) });
  await press(page, planet.getByRole("slider", { name: "The distance from the centre" }), "ArrowLeft", 9);
  await expect(planet).toContainText("Here you are heavier than on the surface.");

  await open(page, "/read/dev.ana.flux.light.two-numbers");
  const pulse = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The time" }) });
  await press(page, pulse.getByRole("slider", { name: "The time" }), "ArrowRight", 4);
  await expect(pulse).toContainText("The work of E round the loop is");
});

test("a push, a shot, a mixture and a chain", async ({ page }) => {
  await open(page, "/read/dev.ana.ends.green.here-and-there");
  const push = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The first place" }) });
  await expect(push).toContainText("It gives way by 0.231.");
  await press(page, push.getByRole("slider", { name: "The second place" }), "ArrowLeft", 8);
  await expect(push).toContainText("Here both are the same experiment.");

  await open(page, "/read/dev.ana.ends.tones.half-turns");
  const shoot = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "Lambda" }) });
  await expect(shoot).toContainText("The shot misses the right end.");
  await shoot.getByRole("button", { name: "Go to the next tone" }).click();
  await expect(shoot).toContainText("This is tone 2, λ = 20.52.");
  await expect(shoot).toContainText("one zero");

  await open(page, "/read/dev.ana.ends.basis.tones-nobody-heard");
  const mix = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The number of tones" }) });
  await mix.getByRole("button", { name: "the constant 1" }).click();
  await expect(mix).toContainText("At the two ends the sum is always 0.");

  await open(page, "/read/dev.ana.ends.chain.lost-nail");
  const chain = page.locator(".plate").filter({ has: page.getByRole("slider", { name: "The tone" }) });
  await press(page, chain.getByRole("slider", { name: "The tone" }), "ArrowRight", 2);
  await expect(chain).toContainText("The still points are at 0.077 and 0.407 of the height.");
});
