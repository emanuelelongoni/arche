import { NEON_AUTH_SESSION_COOKIE_NAME } from "@neon/auth/server";
import { expect, test, type Page } from "@playwright/test";
import { signIn } from "./account";

const step = (n: number) => ({ href: `/read/dev.grp.actions.torsor.points-without-origin`, title: `Page ${n}`, at: n });

async function openAccount(page: Page, withPath = false) {
  if (withPath) {
    const trigger = page.getByRole("button", { name: "Your journey and account" });
    await trigger.focus();
    await page.keyboard.press("Enter");
    await expect(trigger).toHaveAttribute("aria-expanded", "true");
    await expect(page.getByRole("navigation", { name: "Journey and account" })).toContainText("Groups");
    await page.keyboard.press("Escape");
    await expect(trigger).toBeFocused();
    await expect(trigger).toHaveAttribute("aria-expanded", "false");
    await page.keyboard.press("Space");
    await page.keyboard.press("Tab");
    await expect(page.getByRole("link", { name: /^Your journey/ })).toBeFocused();
    await page.keyboard.press("Tab");
    const link = page.getByRole("link", { name: "Your account", exact: true });
    await expect(link).toBeFocused();
    await expect(link).toHaveAttribute("href", "/account");
    await page.keyboard.press("Enter");
    await expect(page).toHaveURL(/\/account$/);
    return;
  }
  const account = page.getByRole("banner").getByRole("link", { name: "Your account" });
  await expect(account).toHaveAttribute("href", "/account");
  await expect(account).toBeInViewport();
  const box = (await account.boundingBox())!;
  expect(Math.min(box.width, box.height)).toBeGreaterThanOrEqual(44);
  expect(box.x + box.width).toBeGreaterThan(page.viewportSize()!.width - 100);
  await account.focus();
  await page.keyboard.press("Shift+Tab");
  await page.keyboard.press("Tab");
  await expect(account).toBeFocused();
  await expect(account).toHaveCSS("outline-style", "solid");
  await page.keyboard.press("Enter");
  await expect(page).toHaveURL(/\/account$/);
}

for (const width of [390, 1280]) {
  test(`home follows sign-in, a first journey and sign-out at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    await page.goto("/");
    await expect(page.locator(".stage h1")).toBeVisible();
    await expect(page.locator(".face")).toBeVisible();
    await openAccount(page);
    await expect(page.getByLabel("Your email address")).toBeVisible();
    await signIn(page, `home${width}`);
    await page.getByRole("link", { name: "Archē, to the front page" }).click();
    await expect(page).toHaveURL(/\/$/);
    await expect(page.locator("#main h1")).toHaveText("What do you want to understand?");
    await expect(page.locator("#main canvas[role]")).toBeVisible();
    await expect(page.locator("main.front, #top nav, #tabs")).toHaveCount(0);
    await expect(page.getByText("Your journey", { exact: true })).toHaveCount(0);
    await expect(page.getByRole("heading", { name: "Look around" })).toBeVisible();
    await expect(page.getByRole("link", { name: "Find anything" })).toBeVisible();
    await page.locator('[data-go="subject-groups"]').click();
    await expect(page).toHaveURL(/\/#journey$/);
    await page.locator(".next [data-know]").first().click();
    await expect(page.locator(".bar")).toContainText("1 of");
    const next = await page.locator(".next h2 a").innerText();
    await page.goto("/");
    await expect(page.locator("#main h1")).toHaveText("Groups");
    await expect(page.locator('[data-shape="tree"]')).toHaveAttribute("aria-pressed", "true");
    await expect(page.locator(".tree .stage.now")).toBeVisible();
    await expect(page.locator(".next h2 a")).toHaveText(next);
    await expect(page.locator(".bar")).toContainText("1 of");
    await openAccount(page, true);
    await page.getByRole("button", { name: "Sign out", exact: true }).click();
    await expect(page.getByLabel("Your email address")).toBeVisible();
    await page.getByRole("link", { name: "Archē, to the front page" }).click();
    await expect(page.locator(".stage h1")).toBeVisible();
    await expect(page.locator(".face")).toBeVisible();
    await expect(page.locator("#main")).toHaveCount(0);
  });
}

test("a stale account cookie still opens the guest homepage", async ({ page, baseURL }) => {
  await page.context().addCookies([{ domain: new URL(baseURL!).hostname, path: "/", name: NEON_AUTH_SESSION_COOKIE_NAME, value: "expired", secure: true }]);
  expect((await page.context().cookies(baseURL)).map((c) => c.name)).toContain(NEON_AUTH_SESSION_COOKIE_NAME);
  await page.goto("/");
  await expect(page.locator(".stage h1")).toBeVisible();
  await expect(page.locator(".face")).toBeVisible();
});

test("a visitor finds Reference under the page of the day, and no advertisement", async ({ page }) => {
  await page.goto("/");
  await expect(page.locator(".yours, .welcome, .hello, .day-ways")).toHaveCount(0);
  // Its name is there for whoever hears the page, and nobody sees it.
  const name = page.locator(".face").getByRole("heading", { name: "Reference" });
  expect((await name.boundingBox())!.height).toBeLessThanOrEqual(1);
  await expect(page.locator(".face footer").getByRole("link", { name: "Reference" })).toHaveAttribute("href", "/library");
  await expect(page.getByText(/Drafts, written by AI/)).toBeVisible();
  await page.getByRole("link", { name: "About Archē" }).click();
  await expect(page.getByRole("heading", { level: 1 })).toHaveText("A free place to study seriously, for a lifetime.");
  const card = page.locator(".welcome__card");
  await card.scrollIntoViewIfNeeded();
  // The question changes with the day. One of them asks for numbers, and its button waits until they are written.
  for (const field of await card.getByRole("textbox").all()) await field.fill("1");
  await card.getByRole("button").first().click();
  await expect(card.locator(".drill__after")).toBeVisible();
  // To try the question is not to begin.
  expect(await page.evaluate(() => localStorage.getItem("arche-drills"))).toBeNull();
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
  // The page of the day is fetched first, and the mark follows it a moment later. check() would look too early.
  await page.getByLabel("The page of the day").click();
  await expect(page.getByLabel("The page of the day")).toBeChecked();
  await expect(page.locator(".stage")).toBeVisible();
  await page.reload();
  await expect(page.locator(".stage")).toBeVisible();
  await expect(page.locator(".face")).toHaveCount(0);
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
