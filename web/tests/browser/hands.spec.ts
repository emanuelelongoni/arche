import { expect, test, type Page } from "@playwright/test";
import { open } from "./plates";

const WALK = "/read/dev.ana.contract.banach.repeating-a-step";
const PRODUCT = "/read/dev.cat.products.comparison.known-by-arrows";
const press = (at: { getByRole: Page["getByRole"] }, name: string | RegExp) => at.getByRole("button", { name, exact: true }).click();

/** Any reading can be looked at in this way: READINGS=dev.a,dev.b npx playwright test --trace off hands.spec -g "every width" */
const FORMS = [WALK, PRODUCT, "/read/dev.grp.actions.cauchy.rotating-tuples", "/read/dev.lin.svd.axes.cross-on-rubber", "/read/dev.set.maps.composite.the-way-back"];
for (const at of process.env.READINGS?.split(",").map((id) => `/read/${id}`) ?? FORMS)
  test(`${at}: fits every width, and nothing that is taken in hand lies over the text`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    for (const width of [1440, 1194, 834, 390]) {
      await page.setViewportSize({ width, height: 900 });
      await open(page, at);
      await expect(page.locator(".comeback")).toBeVisible();
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
      const faults = await page.locator(".plate").evaluateAll((all) =>
        all.flatMap((plate, i) => {
          const r = plate.getBoundingClientRect();
          const out = [...plate.querySelectorAll(":is(svg.art, p, button)")].filter((x) => {
            const s = x.getBoundingClientRect();
            return s.width > 0 && (s.left < r.left - 1 || s.right > r.right + 1 || s.top < r.top - 1 || s.bottom > r.bottom + 1);
          });
          return r.height < 80 ? [`plate ${i} is empty`] : out.map((x) => `plate ${i}: ${x.tagName} ${x.textContent!.slice(0, 30)}`);
        }),
      );
      expect(faults, String(width)).toEqual([]);
    }
    await expect(page.locator(".katex-error")).toHaveCount(0);
    expect(errors).toEqual([]);
  });

test("a number in a sentence changes the sentence and the picture, by key and by hand", async ({ page }) => {
  await open(page, WALK);
  const start = page.getByRole("slider", { name: "The number to start from" }).first();
  await start.focus();
  await page.keyboard.press("ArrowRight");
  await expect(start).toHaveText("11");
  await expect(page.getByRole("slider", { name: "Start of a walk: Halve and add 1" }).first()).toHaveAttribute("aria-valuenow", "11");
  const box = (await start.boundingBox())!;
  await page.mouse.move(box.x + 5, box.y + 5);
  await page.mouse.down();
  await page.mouse.move(box.x + 5 - 14 * 9, box.y + 5, { steps: 5 });
  await page.mouse.up();
  await expect(start).toHaveText("2");
  await expect(page.locator(".prose", { has: page.locator(".scrub") }).first()).toContainText("From 2 you get 2, again and again.");
});

test("the reader's own step goes through the proof", async ({ page }) => {
  await open(page, WALK);
  const field = page.locator(".ownstep .field");
  await field.scrollIntoViewIfNeeded();
  const b = (await field.boundingBox())!;
  const draw = async (points: [number, number][]) => {
    await page.mouse.move(b.x + points[0][0] * b.width, b.y + (1 - points[0][1]) * b.height);
    await page.mouse.down();
    for (const [x, y] of points.slice(1)) await page.mouse.move(b.x + x * b.width, b.y + (1 - y) * b.height, { steps: 12 });
    await page.mouse.up();
  };
  await draw([[0.02, 0.7], [0.98, 0.4]]);
  await expect(page.locator(".ownstep__said")).toContainText("A contraction.");
  const bench = page.locator(".bench");
  await press(bench, "Carry my own step through");
  await expect(bench.locator(".bench__own")).toHaveCount(5);
  await field.scrollIntoViewIfNeeded();
  Object.assign(b, await field.boundingBox());
  await draw([[0.02, 0.1], [0.4, 0.95], [0.6, 0.05], [0.98, 0.9]]);
  await expect(page.locator(".ownstep__said")).toContainText("Not a contraction.");
  await expect(bench.locator(".bench__own").last()).toContainText("Yours stops here.");
});

test("the bench: a wrong line is answered, the right one opens the example, and all goes back", async ({ page }) => {
  await open(page, "/atom/ana.contract.banach");
  const bench = page.locator(".bench");
  const line = (n: number) => bench.locator(".lines button").nth(n - 1);
  await line(5).click();
  await expect(bench.locator(".bench__say")).toContainText("In all it rests on all the conditions.");
  await bench.locator(".cond").nth(3).click();
  await line(2).click();
  await expect(bench.locator(".bench__say")).toContainText("Line 2 still stands. It does not need this condition");
  await line(7).click();
  await expect(bench.locator(".bench__say")).toContainText("an earlier line is lost before it");
  await line(5).click();
  await expect(bench.locator(".bench__ex")).toContainText("which is not a fraction");
  await expect(bench.locator('[data-state="stands"]')).toHaveCount(5);
  await press(bench, "Put it back");
  await expect(bench.locator("[data-state]")).toHaveCount(0);
});

test("remainders, a refuted claim, a sentence in another world", async ({ page }) => {
  await open(page, PRODUCT);
  const trick = page.locator(".plate", { has: page.locator(".trick") });
  await press(trick, "0 to 11, by 2 and 6");
  await press(trick, "Remainders 0 and 1");
  await expect(trick).toContainText("Then you made a mistake.");
  await press(trick, "Show every place");
  await expect(trick).toContainText("Some places are empty, and some are taken more than once.");
  const refute = page.locator(".plate", { has: page.locator(".refute") });
  await press(refute, "S = 4");
  await expect(refute).toContainText("4 does not divide 18.");
  await press(refute, "S = 6");
  await expect(refute).toContainText("6 divides 12 and 18, but not 3.");
  await press(refute, "The next claim");
  await expect(refute.locator(".big")).toHaveText("I say that 12 is a product of 12 and 18.");
  const [says, proof] = [page.locator(".plate", { hasText: "The same sentence, said of" }), page.locator(".plate", { hasText: "The same proof, told in" })];
  const shown = (at: typeof says) => at.locator(".world > div:not([data-off])");
  const height = (at: typeof says) => at.evaluate((x) => x.getBoundingClientRect().height);
  const before = [await height(says), await height(proof)];
  await press(says, "Whole numbers, by division");
  await expect(shown(says)).toContainText("greatest common divisor");
  // The proof further down is told in the world that was chosen for the statement, and the other way round.
  await expect(proof.getByRole("button", { name: "Whole numbers, by division" })).toHaveAttribute("aria-pressed", "true");
  await expect(shown(proof)).toContainText("two positive whole numbers that divide each other are equal");
  await press(proof, "Real numbers, by size");
  await expect(shown(says)).toContainText("It is the smaller of the two.");
  expect([await height(says), await height(proof)]).toEqual(before);
});

test("coming back: the parts fold to their questions, one opens again, and the address remembers", async ({ page }) => {
  await open(page, `${WALK}#again`);
  const parts = page.locator(".part[data-back]");
  await expect(parts).toHaveCount(8);
  await expect(page.getByText("Suppose two walkers stand on two fixed points")).toBeHidden();
  const one = parts.filter({ hasText: "At most one solution" });
  await one.getByText("Compare").click();
  await expect(one).toContainText("Only the distance");
  await press(one, "Read this part again");
  await expect(page.getByText("Suppose two walkers stand on two fixed points")).toBeVisible();
  await press(page, "Read it");
  await expect(page.locator(".part[data-back]")).toHaveCount(0);
});

test("coming back to a theorem: its statement folds too, and what is for practice stays", async ({ page }) => {
  await open(page, "/atom/ana.contract.banach");
  const statement = page.locator(".folio__says");
  await expect(statement).toBeVisible();
  await expect(page.locator(".comeback")).toHaveCount(1);
  await press(page, "Come back to it");
  await expect(page.locator(".part[data-back]")).toHaveCount(7);
  await expect(statement).toBeHidden();
  await expect(page.locator(".around")).toBeHidden();
  await expect(page.locator(".bench")).toBeHidden();
  await expect(page.getByText("A walk with small mistakes")).toBeVisible();
  const first = page.locator(".part[data-back]").first();
  await first.getByText("Compare").click();
  await expect(first).toContainText("The space is complete and not empty.");
  await press(first, "Read this part again");
  await expect(statement).toBeVisible();
  // A page without questions has no such choice.
  await open(page, "/atom/grp.cosets.coset-equality");
  await expect(page.locator(".folio__says")).toBeVisible();
  await expect(page.locator(".comeback")).toHaveCount(0);
});

test("without scripts the text says everything", async ({ browser }) => {
  const page = await (await browser.newContext({ javaScriptEnabled: false })).newPage();
  await page.goto(WALK);
  await expect(page.getByText("Wherever you begin, you are drawn to")).toBeVisible();
  await expect(page.locator(".aloud").first()).toContainText("the distance from x to y");
  await expect(page.getByText("Suppose two walkers stand on two fixed points")).toBeVisible();
});
