import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

/** The plates of a reading in which this group stands. */
const plates = async (page: Page, id: string, label: string) => {
  await open(page, `/read/${id}`);
  return page.locator(".plate", { has: page.getByRole("group", { name: label }) });
};
const press = (at: Locator, name: string) => at.getByRole("button", { name, exact: true }).click();

test("pixels: the partners obey the fourth rule, the neighbours do not", async ({ page }) => {
  const plate = await plates(page, "dev.top.nearness.axioms.all-around", "The set N");
  await expect(plate).toContainText("The fourth rule breaks at 2, 7 and 8.");
  await press(plate, "itself and its partner: 0 with 1, 2 with 3, …");
  await expect(plate).toContainText("The fourth rule holds for this N, and U is open.");
  await press(plate, "1");
  await press(plate, "9");
  await press(plate, "6");
  await expect(plate).toContainText("The fourth rule holds");
  await press(plate, "7");
  await press(plate, "8");
  await expect(plate).toContainText("N lies around each of its pixels. It is open.");
});

test("the reader's own set goes from the closure to the game, and one set gives fourteen", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.touching.from-outside", "Your set A");
  await expect(all).toHaveCount(2);
  const [three, game] = [all.nth(0), all.nth(1)];
  await expect(three).toContainText("neither open nor closed");
  await press(game, "Show all that can come up");
  await expect(game).toContainText("6 different sets. That is all that your set gives.");
  await press(three, "with a hole");
  await press(three, "The number 4: out");
  await press(three, "Between 4 and 5: nothing");
  await press(three, "Between 4 and 5: all numbers");
  await expect(three).toContainText("The boundary contains the whole interval from 4 to 5");
  await press(three, "The number 4: in");
  await press(three, "Between 3 and 4: nothing");
  await press(three, "Between 3 and 4: all numbers");
  await press(three, "Between 3 and 4: the fractions");
  await press(three, "The number 0: out");
  await press(game, "Add what touches");
  await press(game, "Swap");
  await expect(game).toContainText("3 different sets so far.");
  await press(game, "Show all that can come up");
  await expect(game).toContainText("14 different sets. More is not possible");
});

test("arrows make a space: the second law adds one, and one cannot go alone", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.preorders.arrows-between-points", "The arrows of your space");
  await expect(all).toHaveCount(3);
  const first = all.nth(0);
  await expect(first).toContainText("6 open sets");
  await first.getByRole("button", { name: "Arrow from 2 to 3" }).press("Enter");
  await expect(first).toContainText("The second law has added 1 ≤ 3.");
  await first.getByRole("button", { name: "Arrow from 1 to 3" }).press("Enter");
  await expect(first).toContainText("This arrow cannot go alone.");
  await expect(all.nth(2)).toContainText("6 different topologies of the 29");
  await press(all.nth(1), "3");
  await expect(all.nth(1)).toContainText("It converges to 1, 2 and 3.");
});

test("a family on three points, and a list of all primes", async ({ page }) => {
  const all = await plates(page, "dev.top.nearness.base-criterion.a-few-sets", "Your family");
  await expect(all.nth(0)).toContainText("No member around 2 fits into the intersection {2}.");
  await expect(all.nth(1)).toContainText("One intersection had to be added: {2}.");
  await press(all.nth(0), "{2}");
  await expect(all.nth(0)).toContainText("Your family is a base.");
  await expect(all.nth(1)).toContainText("No intersection was missing.");
  const primes = page.locator(".plate", { has: page.getByRole("group", { name: "All primes, supposedly" }) });
  for (const p of ["7", "11", "13"]) await press(primes, p);
  await expect(primes).toContainText("P(1, 30030) contains 30031 = 59 · 509.");
});

test("figures of strokes: digits that are one space", async ({ page }) => {
  const plate = await plates(page, "dev.top.nearness.homeomorphism-tests.the-same-space", "Your figure");
  await expect(plate).toContainText("The 4 is the same space as the 3.");
  await press(plate, "Begin with the 6");
  await expect(plate).toContainText("The 6 is the same space as the 9.");
  await press(plate, "Begin with the 8");
  await expect(plate).toContainText("No other digit is the same space as the 8.");
  await plate.getByRole("button", { name: "The stroke in the middle" }).press("Enter");
  await expect(plate).toContainText("No other digit is the same space as the 0.");
});

test("a ball in a ball: on the rim there is no room", async ({ page }) => {
  const plate = await plates(page, "dev.top.limits.continuity.open-sets-only", "Whose large ball");
  await expect(plate).toContainText("There is room for the radius 0.55.");
  await press(plate.getByRole("group", { name: "Whose large ball" }), "the king");
  const q = plate.getByRole("slider", { name: "The point q" });
  await expect(async () => {
    await q.press("ArrowRight");
    await expect(q).toHaveAttribute("aria-valuetext", /1\.00 to the right/, { timeout: 50 });
  }).toPass({ intervals: [10] });
  await expect(plate).toContainText("Now q lies on the rim, and there is no room at all.");
  await q.press("ArrowRight");
  await expect(plate).toContainText("Now q lies outside.");
});

test("a torn curve: some V notices it, another does not", async ({ page }) => {
  const plate = await plates(page, "dev.top.limits.continuity.open-sets-only", "A curve to begin with");
  await expect(plate).toContainText("is not open.");
  // V is moved up to the edge of the height after the tear, and then past it.
  const upper = plate.getByRole("slider", { name: "The upper edge of V" });
  await expect(async () => {
    await upper.press("ArrowUp");
    await expect(plate).toContainText("this V does not notice it", { timeout: 50 });
  }).toPass({ intervals: [10] });
  await press(plate, "always the same");
  await expect(plate).toContainText("It is one interval without ends.");
  await press(plate, "a hill and a valley");
  await expect(plate).toContainText("this curve has no tear");
});

test("measuring day by day: greater than 0 is heard one day, equal to 0 never", async ({ page }) => {
  const plate = await plates(page, "dev.top.sierpinski.restore.two-point-maps", "The question");
  await expect(plate).toContainText("Wait until day 4.");
  const day = plate.getByRole("slider", { name: "The day" });
  await expect(async () => {
    await day.press("ArrowRight");
    await expect(plate).toContainText("Now you know it: yes.", { timeout: 50 });
  }).toPass({ intervals: [10] });
  const x = plate.getByRole("slider", { name: "The number x" });
  for (let i = 0; i < 12; i++) await x.press("ArrowLeft");
  await expect(plate).toContainText("It is false, and no day will tell you so.");
  await press(plate, "Is x = 0?");
  await expect(plate).toContainText("It is true, and no day will confirm it.");
});

test("the lost list: what is missing, and what the other key makes of it", async ({ page }) => {
  const all = await plates(page, "dev.top.sierpinski.restore.two-point-maps", "Your list");
  await expect(all).toHaveCount(2);
  const [list, key] = [all.nth(0), all.nth(1)];
  await press(list, "a row lost");
  await expect(list).toContainText("With 110 and 011 the list must have their smaller values, 010.");
  await expect(key).toContainText("No space has this list.");
  await press(list, "010");
  await expect(key).toContainText("Each key gives a space, but not the same one.");
  await press(key, "all of them");
  await expect(key).toContainText("Both keys give the same open sets.");
});

test("finitely many pairs are enough for a set that keeps away from 0", async ({ page }) => {
  await open(page, "/read/dev.top.separation.compact.enough-opens");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Take one more pair" }) });
  const more = plate.getByRole("button", { name: "Take one more pair" });
  for (let i = 0; i < 4; i++) await more.click();
  await expect(plate).toContainText("5 pairs, and a part of K is still uncovered.");
  await plate.getByRole("slider").press("ArrowRight");
  await expect(async () => {
    if (await more.isEnabled()) await more.click();
    await expect(plate).toContainText("pairs are enough.", { timeout: 50 });
  }).toPass({ intervals: [10] });
  await press(plate, "Give all back");
  await expect(plate).toContainText("No pair yet.");
});

test("with half of the radius a ball that reaches x stays inside", async ({ page }) => {
  const plate = await plates(page, "dev.top.base.construct.countable-lists", "The radius around a");
  await expect(plate).toContainText("It reaches back to x, but it leaves the large ball.");
  await press(plate, "½ ε");
  await expect(plate).toContainText("It does both.");
});

test("polygons: points above only do not reach the length of the circle", async ({ page }) => {
  await open(page, "/read/dev.top.net.recover.stages");
  const plate = page.locator(".plate", { has: page.getByRole("button", { name: "Only above" }) });
  for (let i = 0; i < 4; i++) await press(plate, "Only above");
  await expect(plate).toContainText("It is the points below that are missing.");
  for (let i = 0; i < 2; i++) await press(plate, "Halve every arc");
  await expect(plate).toContainText("this length is nearly that of the circle.");
});

test("the price of open sets: what is bought brings more with it, and costs arrivals", async ({ page }) => {
  const plate = await plates(page, "dev.top.built.initial.every-open-set-has-a-price", "Sets to buy");
  await expect(plate).toContainText("9 of the 9 maps are continuous.");
  await press(plate, "{1}");
  await press(plate, "{2}");
  await expect(plate).toContainText("With these you have to take {1, 2} as well.");
  await press(plate, "{3}");
  await expect(plate).toContainText("8 of the 8 maps are continuous.");
  await expect(plate).toContainText("3 of the 9 maps are continuous.");
});

test("orbits of shifts: the room shrinks with n, and glued numbers have none", async ({ page }) => {
  await open(page, "/read/dev.top.built.orbit-space.when-orbits-stay-apart");
  const plate = page.locator(".plate");
  await expect(plate).toContainText("The room for each is 0.170.");
  await plate.getByRole("slider", { name: "The denominator n" }).press("ArrowRight");
  await expect(plate).toContainText("never more than 1/8");
  await plate.getByRole("slider", { name: "The number y" }).press("ArrowLeft");
  for (let i = 0; i < 17; i++) await plate.getByRole("slider", { name: "The number y" }).press("ArrowRight");
  await expect(plate).toContainText("One orbit. The two numbers are glued.");
});

test("a cut: the theorem speaks only if both pieces keep the point and agree", async ({ page }) => {
  const plate = await plates(page, "dev.top.built.patching.cut-and-join", "Who keeps the point 2");
  await expect(plate).toContainText("Together they are no function at all.");
  await press(plate, "the left one");
  await expect(plate).toContainText("Each piece is continuous, and the whole jumps.");
  for (let i = 0; i < 4; i++) await plate.getByRole("slider", { name: "Where the left curve comes to 2" }).press("ArrowUp");
  await expect(plate).toContainText("Continuous, but not because of the theorem.");
  await press(plate, "both pieces");
  await expect(plate).toContainText("Together they are one continuous function.");
});

test("endless lists: with gates everywhere only 0 passes, for one map or for another", async ({ page }) => {
  const plate = await plates(page, "dev.top.built.product-map.all-coordinates", "The map");
  await expect(plate).toContainText("Exactly the t with |t| < 1/4 pass");
  const many = plate.getByRole("slider", { name: "How many entries are restricted" });
  for (let i = 0; i < 9; i++) await many.press("ArrowRight");
  await expect(plate).toContainText("t = 0.20 fails at entry number 5.");
  await expect(plate).toContainText("Only t = 0 passes.");
  await press(plate, "1 everywhere");
  await expect(plate).toContainText("though this map does not notice it");
  await press(plate, "(t, 2t, 3t, …)");
  await expect(plate).toContainText("Only t = 0 passes.");
});

test("a function on a glued interval has to agree with itself", async ({ page }) => {
  const plate = await plates(page, "dev.top.built.quotient-map.the-superfluous-point", "What is glued");
  await expect(plate).toContainText("This is no function on the glued space.");
  await press(plate, "Make it fit");
  await expect(plate).toContainText("it is continuous there.");
  await press(plate, "all from ¼ to ¾");
  await expect(plate).toContainText("¼ and ½ are one point now.");
});

test("two climbers reach the summit of the reader's own mountain", async ({ page }) => {
  const plate = await plates(page, "dev.top.limits.pushout.factor.two-climbers", "A mountain to begin with");
  await expect(plate).toContainText("The first climber turns round twice, the second turns round twice.");
  await press(plate, "no dip in the east");
  await expect(plate).toContainText("The first climber never turns round, the second turns round twice.");
});

test("two decisions about large sets fix the limit, and a move changes it", async ({ page }) => {
  const plate = await plates(page, "dev.top.filters.compact-tests.every-set-decided", "By 2");
  await expect(plate).toContainText("The limit is not decided yet.");
  await press(plate, "the odd ones");
  await expect(plate).toContainText("The limit is 1.0.");
  await press(plate, "the even ones");
  await expect(plate).toContainText("The limit is not decided yet.");
  await press(plate, "3, 6, 9, …");
  await expect(plate).toContainText("The limit is 2.0.");
  await expect(plate).toContainText("This limit does not ignore a move.");
});

test("remainders that settle down, and some that never do", async ({ page }) => {
  const plate = await plates(page, "dev.top.filters.extend.settling-down", "The sequence");
  await expect(plate).toContainText("From the term number 6 on, all terms are 7-close to each other.");
  await plate.getByRole("slider", { name: "The number k" }).press("ArrowRight");
  await expect(plate).toContainText("8-close to each other.");
  await press(plate, "2, 4, 8, …");
  await expect(plate).toContainText("But for another k they do change for ever.");
  await press(plate, "1, 2, 3, …");
  await expect(plate).toContainText("For k = 8 the remainders never stop changing.");
});

test("one sentence, four families: with 0 itself in every set the limit is lost", async ({ page }) => {
  const plate = await plates(page, "dev.top.filters.filters-suffice.close-enough", "The family");
  await expect(plate).toContainText("Not yet:");
  const r = plate.getByRole("slider", { name: "The number r" });
  await expect(async () => {
    await r.press("ArrowRight");
    await expect(plate).toContainText("f sends all of B into V.", { timeout: 50 });
  }).toPass({ intervals: [10] });
  await press(plate, "t → 0 from the right");
  await expect(plate).toContainText("This y is not the limit along the family.");
  await press(plate, "around 0, with 0");
  await expect(plate).toContainText("this says that f is not continuous at 0.");
});

test("a sequence comes back to a cluster point, and not to another one", async ({ page }) => {
  const plate = await plates(page, "dev.top.filters.nets-suffice.many-early-stages", "The sequence");
  await expect(plate).toContainText("After the stage 5 it comes back into U, at the stage 6.");
  const x = plate.getByRole("slider", { name: "The point x" });
  for (let i = 0; i < 10; i++) await x.press("ArrowDown");
  await expect(plate).toContainText("This x is no cluster point");
  await press(plate, "1/2, 1/3, 2/3, 1/4, …");
  await expect(plate).toContainText("This x is a cluster point");
});

test("points from the sets of a list need not arrive, points from what the sets have in common must", async ({ page }) => {
  const plate = await plates(page, "dev.top.filters.first-countable.a-lamp-for-every-number", "The sets to choose from");
  await expect(plate).toContainText("In the large sets your points stay at 0.60. The sequence does not converge to 0");
  const second = plate.getByRole("slider", { name: "The second point" });
  for (let i = 0; i < 12; i++) await second.press("ArrowDown");
  await expect(plate).toContainText("This sequence converges to 0. But only because every second point is 0 itself");
  await second.press("ArrowUp");
  await expect(plate).toContainText("But make W smaller.");
  await plate.getByRole("group", { name: "The sets to choose from" }).getByRole("button").nth(1).click();
  await expect(plate).toContainText("You cannot prevent it: from n = 5 on the whole set Vn lies in W.");
});

test("further terms move the sum as far as one likes, unless p is greater than 1", async ({ page }) => {
  const plate = await plates(page, "dev.top.filters.unordered-sums.no-first-term", "The signs");
  await expect(plate).toContainText("So there is no unordered sum.");
  await plate.getByRole("slider", { name: "The exponent p, in tenths" }).press("ArrowRight");
  await expect(plate).toContainText("So the finite sums settle down");
});

test("three friends and other directions: one number stays, and only 0 lets them agree", async ({ page }) => {
  const plate = await plates(page, "dev.top.sheaves.exact.around-the-lamp", "The direction");
  await expect(plate).toContainText("they differ by 0, 0 and 1 turns.");
  await plate.getByRole("slider", { name: "The numbers of the third friend" }).press("ArrowDown");
  await expect(plate).toContainText("they differ by 0, −1 and 0 turns.");
  await expect(plate).toContainText("= −1, whatever turns you add.");
  await press(plate, "forward and back");
  await expect(plate).toContainText("So nothing prevents them from agreeing.");
  await plate.getByRole("slider", { name: "The numbers of the third friend" }).press("ArrowUp");
  await expect(plate).toContainText("All three agree.");
});

test("a pattern of overlaps: a filled triangle forces a sum, an edge opens a way around", async ({ page }) => {
  await open(page, "/read/dev.top.sheaves.nerve.impossible-triangle");
  const plate = page.locator(".plate");
  await expect(plate).toContainText("So 6 − 4 − 1 = 1 is left.");
  await press(plate, "1 2 3");
  await expect(plate).toContainText("So 6 − 4 = 2 are left.");
  await press(plate, "1 2 3");
  await plate.getByRole("button", { name: "Sets 4 and 5 meet" }).press("Enter");
  await expect(plate).toContainText("The group is 0. Nothing obstructs.");
});

test("averages of whole numbers show a direction, and its turns decide", async ({ page }) => {
  await open(page, "/read/dev.top.sheaves.partition.everybody-gives-way");
  const plate = page.locator(".plate");
  await expect(plate).toContainText("This direction turns once on the way around.");
  await plate.getByRole("slider", { name: "The number f 0 1" }).press("ArrowRight");
  await expect(plate).toContainText("This direction does not turn around on the way.");
  await plate.getByRole("slider", { name: "The end of arc 0" }).press("ArrowRight");
  await expect(plate).toContainText("whole numbers are enough to correct your table away.");
});

test("two functions: the same value at a is less than the same germ", async ({ page }) => {
  await open(page, "/read/dev.top.sheaves.sheaf.near-each-point");
  const plate = page.locator(".plate");
  await expect(plate).toContainText("the same value, but not the same germ.");
  await plate.getByRole("slider", { name: "The place a" }).press("ArrowLeft");
  await expect(plate).toContainText("At a they have the same germ.");
  await plate.getByRole("slider", { name: "The point number 5" }).press("ArrowUp");
  await expect(plate).toContainText("At a they have different values");
});

test("a paper ring: turning strips keeps an odd number odd", async ({ page }) => {
  const plate = await plates(page, "dev.top.choices.classes.paper-rings", "How many strips");
  await expect(plate).toContainText("The marks do not fit at two of the three joints.");
  await press(plate, "Turn strips, one after the other");
  await expect(plate).toContainText("The marks fit at all joints.");
  await plate.getByRole("button", { name: "Glue strips 0 and 1 the other way" }).press("Enter");
  await plate.getByRole("button", { name: "Turn over strip 1" }).press("Enter");
  await expect(plate).toContainText("one of the three joints");
  await expect(plate).toContainText("This is a Möbius strip.");
  await press(plate, "5");
  await expect(plate).toContainText("There are 32 ways to glue five strips.");
});
