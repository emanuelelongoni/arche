import { expect, test, type Locator, type Page } from "@playwright/test";

/** The tools come alive one after another, each with its own piece of code: wait for all of them. */
const open = (page: Page, id: string) => page.goto(`/read/dev.${id}`, { waitUntil: "networkidle" });
/** The plate that holds these words. */
const plate = (page: Page, words: string) => page.locator(".plate", { hasText: words });
const press = (at: Locator, name: string | RegExp) => at.getByRole("button", { name, exact: typeof name === "string" }).click();
const key = async (page: Page, at: Locator, ...keys: string[]) => {
  await at.focus();
  for (const k of keys) await page.keyboard.press(k);
};

test("a rule is safe or not, a map is taken apart, a lamp has as many colours as the divisor says", async ({ page }) => {
  await open(page, "set.maps.quotient.what-a-map-forgets");
  const rule = plate(page, "You think of a whole number");
  await expect(rule).toContainText("x2 grows by 12x + 36");
  await press(rule, "2x");
  await expect(rule).toContainText("But 20 leaves 1, and 26 leaves 0.");
  await key(page, rule.getByRole("slider").last(), "ArrowLeft");
  await expect(rule).toContainText("26 leaves the remainder 1.");
  await key(page, rule.getByRole("slider").last(), "ArrowLeft", "ArrowLeft");
  await expect(rule).toContainText("the remainder is always 0");
  const stages = plate(page, "Pull a letter sideways");
  await press(stages, "forgets everything");
  await expect(stages).toContainText("a, b, c, d and e");
  await press(stages, "forgets nothing");
  await expect(stages).toContainText("Nothing is added.");
  await key(page, stages.getByRole("button", { name: /^a, goes to/ }), "ArrowLeft");
  await expect(stages).toContainText("no difference between a and b");
  const lamp = plate(page, "The colours repeat after");
  await expect(lamp).toContainText("1 step of 4 back, 1 step of 6 forwards");
  await key(page, lamp.getByRole("slider").last(), "ArrowRight");
  await expect(lamp).toContainText("No, they may differ.");
  await key(page, lamp.getByRole("slider").first(), "ArrowRight");
  await expect(lamp).toContainText("this lamp has only one colour");
});

test("sets are carried forwards and back by a map that is the same in both parts", async ({ page }) => {
  await open(page, "set.maps.there-and-back.questions-at-a-distance");
  const [meet, round] = [plate(page, "into A′, into both"), plate(page, "to choose A")];
  await expect(meet).toContainText("Not the same.");
  await press(meet, "add 2");
  await expect(meet).toContainText("Your map is injective.");
  await expect(round).toContainText("Nothing is brought along, and with your map nothing ever is");
  await press(meet, "the square");
  await expect(round).toContainText("Brought along: −2.");
  const two = round.getByRole("button", { name: /^2, goes to 4/ });
  // A point can be pressed, and it can be pulled.
  await two.click();
  await expect(round).toContainText("∅ → ∅ → ∅");
  const b = (await two.boundingBox())!;
  await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2);
  await page.mouse.down();
  await page.mouse.move(b.x - 60, b.y + 20, { steps: 6 });
  await page.mouse.up();
  await expect(round.getByRole("button", { name: /^2, goes to 3, not in A/ })).toBeVisible();
  await press(round, "begin below, with B");
  await expect(plate(page, "to choose B")).toContainText("{0, 3, 4} → {−2, 0, 2} → {0, 3, 4}");
});

test("pages that agree, contradict each other or leave a town out; columns with and without a section", async ({ page }) => {
  await open(page, "set.maps.by-parts.known-in-pieces");
  const papers = plate(page, "The paper N prints");
  await expect(papers).toContainText("No list agrees with both pages.");
  await key(page, papers.getByRole("slider", { name: "Town d in N" }), "ArrowRight");
  await expect(papers).toContainText("There is exactly one list.");
  await expect(papers).toContainText("the whole list has 14 twice");
  await key(page, papers.getByRole("slider", { name: "Towns in the paper S" }), "ArrowLeft", "ArrowLeft", "ArrowLeft");
  await expect(papers).toContainText("Nobody prints town e.");
  const columns = plate(page, "The set I has");
  await key(page, columns.getByRole("slider", { name: "Height of column 3" }), "ArrowLeft");
  await expect(columns).toContainText("0 sections.");
  await key(page, columns.getByRole("slider", { name: "Number of columns" }), "ArrowLeft", "ArrowLeft", "ArrowLeft");
  await expect(columns).toContainText("1 section.");
  await expect(columns).toContainText("one way to do nothing");
});

test("the enemy makes all eleven wrong", async ({ page }) => {
  await open(page, "set.maps.choice.hats-in-a-line");
  const enemy = plate(page, "You are the enemy");
  for (const plan of [/next one wears/, /odd number/, /agreed upon/]) {
    await press(enemy, plan);
    for (let i = 0; i < 11 && !(await enemy.getByText("All eleven are wrong.").count()); i++) await press(enemy, /the other hat$/);
    await expect(enemy).toContainText("All eleven are wrong.");
  }
});

test("two tables become one, and a table of composition obeys the laws or not", async ({ page }) => {
  await open(page, "cat.products.arrows.one-after-another");
  const recipes = plate(page, "Pull the numbers of the two small tables");
  await key(page, recipes.getByRole("slider", { name: "eggs for a loaf" }), "ArrowRight");
  await expect(recipes).toContainText("3 · 2 + 2 · 1 = 8");
  await press(recipes, "cups of flour for a picnic: 14");
  await expect(recipes).toContainText("forgets the cakes");
  const own = plate(page, "One object, and the arrows 1, a and b");
  await expect(own).toContainText("Here the brackets matter.");
  await press(own, "b after b is b");
  await press(own, "b after b is 1");
  await expect(own).toContainText("Every arrow can be undone.");
  await press(own, "the last one wins");
  await expect(own).toContainText("a ∘ b = a, but b ∘ a = b");
});

test("values that follow, two arms and two paintings", async ({ page }) => {
  await open(page, "cat.cancel.iso-criteria.what-decides");
  const told = plate(page, "Fractions made of twos and threes");
  await expect(told).toContainText("1 told, 4 follow.");
  await press(told, "9/4: not known");
  await expect(told).toContainText("2 told, 23 follow.");
  await press(told, "nothing");
  await expect(told).toContainText("Nothing told, and yet one follows.");
  const [arms, paint] = [plate(page, "two maps u and v"), plate(page, "The first painting of B")];
  await press(arms, "v, points to d");
  await press(arms, "v, points to a");
  await press(arms, "v, points to b");
  await expect(arms).toContainText("Different before, the same after.");
  await press(paint, "2, painted gold");
  await expect(paint).toContainText("This is the first painting again.");
  await press(paint, "3, painted blue");
  await expect(paint).toContainText("Nobody notices.");
  await press(arms, "one-to-one and onto");
  await expect(paint).toContainText("With this f somebody will always notice");
});

test("divisors: a matching is allowed one way, both ways, or cannot be", async ({ page }) => {
  await open(page, "cat.iso.concrete.there-and-back");
  const p = plate(page, "The divisors of");
  await expect(p).toContainText("It is allowed, but the way back is not.");
  await press(p, "2, goes to 2");
  await press(p, "6, goes to 8");
  await expect(p).toContainText("This matching is not allowed.");
  await press(p, "12 and 18");
  await expect(p).toContainText("There is a better matching.");
  await press(p, "Show me one");
  await expect(p).toContainText("Allowed, there and back");
  await key(page, p.getByRole("slider").first(), "ArrowRight");
  await expect(p).toContainText("13 has 2 divisors, and 18 has 6.");
});

test("cups, tiles and hidden groups", async ({ page }) => {
  await open(page, "cat.maps.isomorphisms-torsor.which-does-nothing");
  const cups = plate(page, "Pull a cup to another saucer");
  await expect(cups).toContainText("Mine looks as if it did nothing.");
  await press(cups, "Draw the saucers in another order");
  await expect(cups).toContainText("neither looks as if it did nothing");
  const tiles = plate(page, "Press a tile beside the empty cell");
  for (let i = 0; i < 3; i++) for (const cell of [1, 0, 2, 3]) await tiles.locator(".tiles > *").nth(cell).click();
  await expect(tiles).toContainText("You have found 12 of the 12 arrows");
  await expect(tiles).toContainText("Everything is as it was.");
  await open(page, "cat.maps.known-by-maps.ask-the-identity");
  const [eight, sixteen] = [plate(page, "with eight elements. Press"), plate(page, "with sixteen elements. Press")];
  await press(eight, "C₂");
  await expect(eight).toContainText("2 are left.");
  await press(eight, "C₄");
  await expect(eight).toContainText("It was the quaternion group.");
  await press(sixteen, "C₂");
  await press(sixteen, "C₄");
  await expect(sixteen).toContainText("No cyclic group will ever tell these three apart.");
  await press(sixteen, "C₄ × C₄");
  await press(sixteen, "the quaternion group");
  await expect(sixteen).toContainText("You have won, with 4 questions.");
});
