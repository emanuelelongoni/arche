import { expect, test, type Page } from "@playwright/test";

const PAGE = "/atom/grp.cosets.lagrange";
const ID = "grp.cosets.lagrange/below-six";

async function signIn(page: Page, who: string) {
  await page.goto("/account");
  await page.getByLabel("Your email address").fill(`${who}@example.org`);
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("123456");
  await page.getByRole("button", { name: "Sign in" }).click();
  await expect(page.getByText(`You are signed in as ${who}@example.org`)).toBeVisible();
}
const place = (page: Page) => page.locator("#below-six details.answer");
async function type(page: Page, words: string) {
  await place(page).locator("summary").click();
  await place(page).locator(".cm-content").fill(words);
}
const ask = (page: Page) => place(page).getByRole("button", { name: "Ask for a review" }).click();
const post = (page: Page, body: object) => page.evaluate(async (b) => (await fetch("/api/review", { method: "POST", body: JSON.stringify(b) })).status, body);

test("reviews are for those who are signed in and invited", async ({ page }) => {
  await page.goto(PAGE);
  await type(page, "All of them commute.");
  await ask(page);
  await expect(place(page).getByRole("status")).toContainText("for readers who are signed in");
  await signIn(page, "stranger");
  expect(await post(page, { id: ID, source: "x" })).toBe(403);
  await page.goto(PAGE);
  await type(page, "All of them commute.");
  await expect(place(page).getByText("sent to Anthropic")).toHaveCount(0);
  await ask(page);
  await expect(place(page).getByRole("status")).toContainText("not open to everyone yet");
});

test("a review stands under the answer, does no harm, and is there again later", async ({ page }) => {
  await signIn(page, "invited");
  expect(await post(page, { id: "none/such", source: "x" })).toBe(404);
  expect(await post(page, { id: ID, source: "x".repeat(12_001) })).toBe(413);
  expect(await post(page, { id: ID })).toBe(400);
  await page.goto(PAGE);
  await type(page, "In a group with 4 elements every element has order $2$, so it is commutative.");
  await expect(place(page).getByText("sent to Anthropic")).toBeVisible();
  await ask(page);
  const review = place(page).getByLabel("Review", { exact: true });
  await expect(review).toContainText("Something seems to be wrong.");
  await expect(review.locator(".paper")).toContainText("so it is commutative.");
  await expect(review.locator(".mark--error")).toHaveText(/^every element has order/);
  await expect(review.getByRole("note")).toHaveCount(1);
  await expect(review.locator(".slip del")).toHaveText("4");
  await expect(review.locator(".slip ins")).toHaveText("four");
  await expect(review.locator("img, a, script")).toHaveCount(0);
  expect(await page.evaluate(() => (window as { broken?: number }).broken)).toBeUndefined();
  await review.getByRole("button", { name: "I disagree" }).click();
  await expect(review).toContainText("You disagreed.");

  await expect(async () => {
    await page.reload();
    await place(page).locator("summary").click();
    await expect(review).toContainText("You disagreed.", { timeout: 3000 });
  }).toPass();
  await place(page).locator(".cm-content").fill("Another answer.");
  await expect(review).toContainText("You have changed your answer since.");
  await ask(page);
  await expect(review).toContainText("No fault found. That does not prove that there is none.");

  await place(page).locator(".cm-content").fill("This will break the form.");
  await ask(page);
  await expect(place(page).getByRole("status")).toContainText("There is no review this time.");

  // Three were asked for. Asked for at once, only as many more are given as the day allows.
  const many = await page.evaluate((id) => Promise.all(Array.from({ length: 19 }, async () => (await fetch("/api/review", { method: "POST", body: JSON.stringify({ id, source: "x" }) })).status)), ID);
  expect(many.filter((s) => s === 200)).toHaveLength(17);
  expect(many.filter((s) => s === 429)).toHaveLength(2);

  // Deleting everything takes the reviews with it, and does not start the day again.
  expect(await page.evaluate(async () => (await fetch("/api/papers?reader=user-invited", { method: "DELETE" })).status)).toBe(200);
  expect(await page.evaluate(async (id) => (await fetch(`/api/review?exercise=${id}`)).json(), ID)).toEqual({ open: true, review: null });
  expect(await post(page, { id: ID, source: "x" })).toBe(429);
});
