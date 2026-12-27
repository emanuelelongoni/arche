import { expect, test, type Locator, type Page } from "@playwright/test";
import { open as alive } from "./plates";

const open = (page: Page, id: string) => alive(page, `/read/dev.${id}`);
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

test("a town of one's own carries out an order or not, and its walk is a picture of the numbers", async ({ page }) => {
  await open(page, "set.numbers.recursion.postman");
  const [town, walk] = [plate(page, "The order: 1 on the door"), plate(page, "Your town once more")];
  await expect(town).toContainText("A quarrel at house 2: 4 is written there, and now it should be 64.");
  await expect(walk).toContainText("6 is the first number that falls on an earlier one: on 2.");
  await press(town, "a circle");
  await press(town, "always the opposite");
  await expect(town).toContainText("It is good luck.");
  await expect(walk).toContainText("wound up on a circle, from its beginning on");
  await key(page, town.getByRole("slider", { name: "The sign of house 0" }), "ArrowLeft");
  await expect(town).toContainText("Something is left over: houses 1, 2, 3, 4 and 5.");
  await press(town, "a road without end");
  await expect(town).toContainText("The order is carried out, and so is every other.");
  await expect(walk).toContainText("No two numbers fall together.");
  // The finger pulls the sign of house 5 back to house 3.
  const five = (await town.getByRole("slider", { name: "The sign of house 5" }).boundingBox())!;
  const three = (await town.getByRole("slider", { name: "The sign of house 3" }).boundingBox())!;
  await page.mouse.move(five.x + five.width / 2, five.y + 50);
  await page.mouse.down();
  await page.mouse.move(three.x + three.width / 2, three.y + 50, { steps: 6 });
  await page.mouse.up();
  await expect(town).toContainText("There is a meeting: 2 and 5 point to 3.");
  await expect(town).toContainText("the endless road");
});

test("shuffles, stamps, sweets, pairs, lists and two orders answer for the example of the reader", async ({ page }) => {
  await open(page, "set.numbers.laws.same-step");
  const cards = plate(page, "Two shuffles of four cards");
  await expect(cards).toContainText("The order matters");
  await key(page, cards.getByRole("slider").first(), "ArrowRight");
  await expect(cards).toContainText("But only because a, done like this, moves no card.");
  await press(cards, "a, and twice a");
  await expect(cards).toContainText("Done once it is a, and done twice it is b.");

  await open(page, "set.numbers.least.nobody-in-the-middle");
  const stamps = plate(page, "Stamps for");
  await expect(stamps).toContainText("From 8 on everything can be paid.");
  await key(page, stamps.getByRole("slider").first(), "ArrowRight", "ArrowRight");
  await expect(stamps).toContainText("There are gaps for ever.");
  const bag = plate(page, "the child and the aunt");
  for (const _ of [1, 2, 3]) await press(bag, "Eat a red one");
  await expect(bag).toContainText("Now the end can be foretold: 19 moves more.");
  await press(bag, "Eat all the blue ones");
  await expect(bag).toContainText("The bag is empty after 22 moves.");

  await open(page, "set.numbers.pairs.minus-times-minus");
  const pairs = plate(page, "place by place");
  await expect(pairs).toContainText("Minus times minus");
  await press(pairs, "place by place");
  await expect(pairs).toContainText("a rule for pairs, and not for integers");

  await open(page, "set.numbers.reals.three-dots");
  const list = plate(page, "the list has to name a place");
  await expect(list).toContainText("From N = 10 on");
  await press(list, "1, 0, 1, 0, …");
  await expect(plate(page, "you may name a place")).toContainText("No place is late enough.");
  const rest = plate(page, "something is left over");
  await expect(rest).toContainText("0.999 is already above 1 − d.");
  await press(rest, "smaller than every 1⁄10ⁿ");
  await press(rest, "Take the smaller one");
  await expect(rest).toContainText("1 − 10d is above every member of the list, and it is smaller than before.");

  await open(page, "set.numbers.unique.three-books");
  const two = plate(page, "the squares of this world");
  await expect(two).toContainText("positive in the usual order, and negative in the other one");
  await key(page, two.getByRole("slider"), "ArrowRight", "ArrowRight", "ArrowRight", "ArrowUp");
  await expect(two).toContainText("It is the square of 1 + √2.");
});

test("islands, calendars, sly rules and ways back answer for the choice of the reader", async ({ page }) => {
  await open(page, "cat.adjunction.equivalence.what-a-computer-misses");
  const islands = plate(page, "six sets, with all maps between them");
  await press(islands, "one of each kind");
  await expect(islands).toContainText("Equivalent to the whole, and a skeleton.");
  await press(islands, "all six");
  await expect(islands).toContainText("864 ways");
  await press(islands, "without the empty one");
  await expect(islands).toContainText("Not equivalent to the whole.");

  await open(page, "cat.families.regroup.brackets");
  const days = plate(page, "Ask both calendars");
  await press(days, "What is your first entry?");
  await expect(days).toContainText("Different answers.");

  await open(page, "cat.natural.power-maps.a-rule-for-everyone");
  const rule = plate(page, "a rule that looks before it answers");
  await press(rule, "slyer");
  await expect(rule).toContainText("Caught.");
  await press(rule, "backwards");
  await expect(rule).toContainText("for everyone.");
  await key(page, rule.getByRole("slider").last(), "ArrowRight");
  await expect(rule).toContainText("Caught.");

  await open(page, "cat.natural.preserves.through-and-back");
  const way = plate(page, "What do you take along?");
  await press(way, "through the symmetries of a square");
  await press(way, "the centre");
  await expect(way).toContainText("This way does not forbid it.");
  await press(way, "the largest commutative quotient");
  await expect(way).toContainText("It comes along.");
});

test("codes, products of graphs and systems with a rule are worked out for the example of the reader", async ({ page }) => {
  await open(page, "cat.pairing.cantor.one-number-two-answers");
  const word = plate(page, "Four letters");
  await press(word, "nothing");
  await expect(word).toContainText("The number 0 is a word too");
  await expect(word.getByRole("button", { name: "One less" })).toBeDisabled();
  await press(word, "One more");
  await expect(word.getByRole("button", { name: "One less" })).toBeEnabled();

  await open(page, "cat.product-examples.slice.twelve-places");
  const graphs = plate(page, "Two graphs, each with the points");
  await press(graphs, "with a loop at each point");
  await expect(graphs).toContainText("5 edges of G, 5 of H, and 25 in the product.");
  await press(graphs, "G: an edge from 0 to 0");
  await expect(graphs).toContainText("4 edges of G, 5 of H, and 20 in the product.");

  await open(page, "cat.quotients.initial-iso.counting-through-everything");
  const systems = plate(page, "the rule goes to the next one");
  await press(systems, "a week to the numbers");
  await expect(systems).toContainText("No arrow from X to Y.");
  await press(systems, "twelve hours to four");
  await expect(systems).toContainText("Exactly one arrow from X to Y.");
});

test("clocks, a word in a proof, two elements and a payment show when there is a best one", async ({ page }) => {
  await open(page, "cat.universal.best-quotient.no-best-clock");
  const clocks = plate(page, "Press the clocks");
  await press(clocks, "Add the clock with 5 hours");
  await press(clocks, "Add the clock with 7 hours");
  await expect(clocks).toContainText("Together: a clock with 420 hours.");

  await open(page, "cat.universal.initial.write-it-once");
  const hole = plate(page, "Put a word into the hole");
  await press(hole, "moves something");
  await expect(hole).toContainText("Now the proof breaks");

  await open(page, "cat.universal.represented.ask-one-group");
  const pair = plate(page, "Choose two elements of a group");
  await press(pair, "the symmetries of a square");
  await expect(pair).toContainText("They commute, and here is the homomorphism.");

  await open(page, "cat.universal.unique.whole-euros");
  const pay = plate(page, "The numbers that divide 60");
  await press(pay, "with 2 as well");
  await expect(pay).toContainText("The best payment for 2 is 2.");
  await press(pay, "4 and 12");
  await expect(pay).toContainText("5 cannot be paid at all.");
});
