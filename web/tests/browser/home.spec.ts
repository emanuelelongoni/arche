import { expect, test } from "@playwright/test";

const step = (n: number) => ({ href: `/read/dev.grp.actions.torsor.points-without-origin`, title: `Page ${n}`, at: n });

test("a visitor is told what this place is, and can try a question", async ({ page }) => {
  await page.goto("/");
  await expect(page.getByRole("heading", { name: "A free place to study seriously, for a lifetime." })).toBeVisible();
  await expect(page.locator(".yours")).toHaveCount(0);
  await expect(page.getByText(/All of them are drafts written by AI/)).toBeVisible();
  const card = page.locator(".welcome__card");
  await card.scrollIntoViewIfNeeded();
  // The question changes with the day. One of them asks for numbers, and its button waits until they are written.
  for (const field of await card.getByRole("textbox").all()) await field.fill("1");
  await card.getByRole("button").first().click();
  await expect(page.getByRole("link", { name: "Find where to begin" })).toBeVisible();
  // To try the question is not to begin.
  expect(await page.evaluate(() => localStorage.getItem("arche-drills"))).toBeNull();
  await page.goto("/about");
  await expect(page.getByRole("heading", { level: 1 })).toHaveText("A free place to study seriously, for a lifetime.");
});
test("somebody who studies here has their next step and their way, and no advertisement", async ({ page }) => {
  const data = (await (await page.request.get("/next/data")).json()) as { readings: { inquiry: string; questions: { id: string }[] }[] };
  const first = data.readings.filter((r) => ["group-laws", "order-of-element", "subgroups"].includes(r.inquiry)).flatMap((r) => (r.questions[0] ? [r.questions[0].id] : []));
  await page.addInitScript(
    ([ids, trail]) => {
      const at = Date.now() - 86_400_000;
      localStorage.setItem("arche-trail", JSON.stringify(trail));
      localStorage.setItem("arche-next", JSON.stringify({ v: 1, far: { groups: 0.3 }, focus: ["groups"], began: at, ended: at + 1e6, goal: "sylow" }));
      localStorage.setItem("arche-drills", JSON.stringify({ v: 1, piles: {}, met: {}, log: (ids as string[]).map((drill, i) => ({ drill, result: "right", given: 0, at: at + i, by: "next" })) }));
    },
    [first, [step(1), step(2), step(3)]] as const,
  );
  await page.goto("/");
  const yours = page.getByRole("region", { name: "Your day" });
  await expect(yours.getByText("Your next step")).toBeVisible();
  await expect(yours.getByRole("heading", { name: "Your goal for the next weeks" })).toBeVisible();
  await expect(yours.locator('.weeks__steps [data-state="now"]')).toHaveCount(1);
  await expect(yours.getByText(/you seem to have \d+ of \d+ readings/)).toBeVisible();
  // What they study comes before the page of the day, until they choose otherwise.
  await expect(page.locator(".stage")).toHaveCount(0);
  // A click, since the page is drawn anew before the button shows the choice, and `check` does not wait for that.
  await page.getByLabel("The page of the day").click();
  await expect(page.getByLabel("The page of the day")).toBeChecked();
  await expect(page.locator(".stage")).toBeVisible();
  await page.reload();
  await expect(page.locator(".stage")).toBeVisible();
  await expect(page.locator(".welcome")).toHaveCount(0);
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(390);
});
test("without an aim there is a goal for the next weeks all the same, from the subjects one chose", async ({ page }) => {
  await page.goto("/about");
  await page.evaluate(() => localStorage.setItem("arche-next", JSON.stringify({ v: 1, far: { groups: 0.3 }, focus: ["groups"], began: 1, ended: 2 })));
  await page.goto("/");
  const yours = page.getByRole("region", { name: "Your day" });
  await expect(yours.locator(".weeks__parts > li").first()).toContainText("Mainly, in groups");
  const parts = await yours.locator(".weeks__parts h4").allTextContents();
  await page.reload();
  await expect(yours.locator(".weeks__parts > li").first()).toBeVisible();
  expect(await yours.locator(".weeks__parts h4").allTextContents()).toEqual(parts);
});
