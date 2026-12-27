import { expect, test } from "@playwright/test";
import { open } from "./plates";

const A = "/read/dev.alg.";

test("heaps of hours are met again under another key", async ({ page }) => {
  await open(page, `${A}structures.quotient.what-one-may-forget`);
  const [sum, later] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await sum.getByRole("button", { name: "three watches", exact: true }).click();
  await expect(sum.locator(".big")).toHaveText("These heaps do not calculate.");
  await expect(later.locator(".big")).toHaveText("Three heaps, and they calculate.");
  await sum.getByRole("button", { name: "same remainder by 4", exact: true }).click();
  await expect(sum.locator(".big")).toHaveText("Four heaps, and they calculate.");
  await expect(later.locator(".big")).toHaveText("These heaps do not calculate.");
});

test("a formula that is typed without brackets gets its value and its tree", async ({ page }) => {
  await open(page, `${A}laws.unique-reading.open-places`);
  const [keys, tree] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await expect(tree).toContainText("Your formula above is not over yet.");
  await keys.locator(".keyrow").getByRole("button", { name: "5", exact: true }).click();
  await expect(keys.locator(".big")).toHaveText("25");
  await expect(keys.locator(".keyrow").getByRole("button", { name: "5", exact: true })).toBeDisabled();
  await expect(tree.locator(".big")).toHaveText("Its length is 5.");
  await tree.getByRole("button", { name: "the levels", exact: true }).click();
  await expect(tree.locator(".big")).toContainText("3");
});

test("two words become a law, and it is decided by comparing them", async ({ page }) => {
  await open(page, `${A}laws.free-unique.nothing-equal-without-reason`);
  const [words, law] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await words.getByRole("button", { name: "ab, ac", exact: true }).click();
  await expect(law).toContainText("not in all semilattices");
  await words.getByRole("group", { name: /^Second word/ }).getByRole("button", { name: "take back", exact: true }).click();
  await words.getByRole("group", { name: /^Second word/ }).getByRole("button", { name: "b", exact: true }).click();
  await expect(law).toContainText("ab = ab");
});

test("a wish that cannot be built has a reason, and with “not” it can be built", async ({ page }) => {
  await open(page, `${A}laws.boolean-operations.box-of-gates`);
  const [order, all] = [page.locator(".plate").nth(0), page.locator(".plate").nth(1)];
  await order.getByRole("button", { name: "exactly one", exact: true }).click();
  await expect(order.locator(".big")).toHaveText("It cannot be built.");
  await expect(all.locator(".big")).toHaveText("It can be built.");
  await order.getByRole("button", { name: "at least two", exact: true }).click();
  await expect(order.locator(".big")).toHaveText("It can be built.");
});

test("whoever learns a language changes the answers, but the third is always the first", async ({ page }) => {
  await open(page, `${A}closure.from-relation.who-speaks-what`);
  const plate = page.locator(".plate").first();
  await expect(plate).toContainText("So Ada can join.");
  await plate.getByRole("button", { name: "Ada", exact: true }).click();
  await plate.getByRole("button", { name: "Eva", exact: true }).click();
  await expect(plate.locator(".big")).toHaveText("The third answer is the first.");
});
