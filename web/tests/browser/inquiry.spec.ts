import { expect, test } from "@playwright/test";

test("the page of an inquiry ends with work to do alone, and what is written is kept", async ({ page }) => {
  await page.goto("/inquiry/fibres");
  const alone = page.locator("#alone");
  await expect(alone.locator(".write")).toHaveCount(3);
  await expect(alone.locator(".katex-error")).toHaveCount(0);

  const one = alone.locator(".write").last();
  const good = one.locator("details", { hasText: "What good work does" });
  await expect(good.locator("li").first()).toBeHidden();
  await good.locator("summary").click();
  await expect(good.locator("li").first()).toBeVisible();

  await one.getByText("Write your work").click();
  await one.locator(".cm-content").fill("I began with the turns of a square.");
  await expect(one.getByText("Kept as you write.")).toBeVisible();
  await page.reload();
  await one.getByText("Your work", { exact: true }).click();
  await expect(one.locator(".cm-content")).toContainText("I began with the turns of a square.");
});

test("a chapter of an inquiry: a piece that answers, a task with its hints, and the way to the next", async ({ page }) => {
  const wrong: string[] = [];
  page.on("pageerror", (e) => wrong.push(e.message));
  await page.goto("/inquiry/homology");
  await page.getByRole("link", { name: /How many holes has a straw/ }).click();
  await expect(page).toHaveURL(/\/inquiry\/homology\/1$/);

  const piece = page.locator(".inq__piece").first();
  await expect(piece).toContainText("The thread goes about both holes.");
  await piece.getByRole("button", { name: "Round no hole" }).click();
  await expect(piece).not.toContainText("The thread goes about both holes.");

  const task = page.locator(".inq__task").first();
  await expect(task.getByText("Our answer")).toBeVisible();
  const ours = task.locator("details", { hasText: "Our answer" }).locator("div").first();
  await expect(ours).toBeHidden();
  await task.getByText("Our answer").click();
  await expect(ours).toBeVisible();

  await page.getByRole("link", { name: /Next chapter/ }).click();
  await expect(page).toHaveURL(/\/inquiry\/homology\/2$/);
  await expect(page.locator(".inq__piece").first().locator("figure")).toBeVisible();
  expect(wrong).toEqual([]);
});

test("the answer to the question of an inquiry is kept, and shown where it is asked again", async ({ page }) => {
  await page.goto("/inquiry/homology/1");
  const now = page.locator(".inq__answer");
  await now.locator(".cm-content").fill("A hole is what a thread goes round. <b>$x$</b>");
  await expect(now.getByText("Kept as you write.")).toBeVisible();
  await page.reload();
  await expect(now.locator(".cm-content")).toContainText("A hole is what a thread goes round.");

  // The chapter in which it is asked for the second time.
  for (let n = 2; n < 9; n++) {
    await page.goto(`/inquiry/homology/${n}`);
    if (await now.count()) break;
  }
  await expect(now.locator(".recall")).toContainText("At the beginning");
  await expect(now.locator(".recall")).toContainText("A hole is what a thread goes round. <b>");
  await expect(now.locator(".recall b")).toHaveCount(0);
});
