import { expect, test } from "@playwright/test";
import { viewNames } from "../../lib/views/types";
import { signIn } from "./account";

test("the header keeps keyboard focus while a link to a reading loads", async ({ page }) => {
  const account = page.getByRole("link", { name: "Your account" });
  await page.route("**/way-data.json", async (route) => {
    await account.focus();
    await route.continue();
  });
  await page.goto("/way#text-dev.grp.cosets.lagrange.equal-cosets");
  await expect(page.locator("#main h1")).toHaveText("Why do all the cosets of a subgroup have the same size?");
  await expect(account).toBeFocused();
  await page.keyboard.press("Enter");
  await expect(page).toHaveURL("/account");
});

test("Look around has today's page and every library view, on desktop and phone", async ({ page }) => {
  const places = ["/day", "/map", ...viewNames.map((id) => `/views/${id}`), "/library", "/plan", "/techniques", "/find"];
  for (const width of [1280, 390]) {
    await page.setViewportSize({ width, height: 844 });
    if (width === 390) await signIn(page, "pictures");
    const path = width === 390 ? "/" : "/way";
    await page.goto(path);
    await expect(page.locator("#main canvas")).toBeVisible();
    await expect(page.locator("#top nav, #tabs")).toHaveCount(0);
    await expect(page.getByRole("heading", { name: "Look around" })).toBeVisible();
    await page.getByRole("link", { name: "Look around" }).click();
    await expect(page).toHaveURL(path + "#more");
    const pictures = page.getByRole("region", { name: "Pictures and stories" });
    await expect(pictures).toBeInViewport();
    for (const href of places) await expect(pictures.locator(`a[href="${href}"]`)).toBeVisible();
    await expect(page.locator('#main a[href="/next"]')).toBeVisible();
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(width);
    await pictures.getByRole("link", { name: /The page of the day/ }).click();
    await expect(page).toHaveURL("/day");
    await expect(page.locator(".stage h1")).toBeVisible();
    await page.goBack();
    await expect(pictures).toBeVisible();
  }
  for (const href of places) expect((await page.request.get(href)).status(), href).toBe(200);
});

test("a guest journey stays in this browser and does not sign the visitor in", async ({ page }) => {
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  await page.locator(".next [data-know]").first().click();
  const next = await page.locator(".next h2 a").innerText();
  await page.goto("/");
  await expect(page.locator("[data-journey] h2")).toHaveText(next);
  await expect(page.locator(".door")).toBeVisible();
  await page.goto("/way#journey");
  await expect(page.locator(".next h2 a")).toHaveText(next);
  await expect(page.locator(".bar")).toContainText("1 of");
});

test("the landscape, reference and paths lead to real pages", async ({ page }) => {
  const errors: string[] = [];
  page.on("pageerror", (e) => errors.push(e.message));
  await page.goto("/way");
  await expect(page.locator("#main canvas")).toBeVisible();
  await page.getByRole("link", { name: "Find a journey" }).click();
  await expect(page.locator(".shelf h1")).toHaveText("Reference");
  await expect(page.locator("#q")).toBeFocused();
  await page.locator("#q").fill("Sylow");
  await expect(page.locator("#hits .hit").first()).toBeVisible();
  await page.setViewportSize({ width: 390, height: 844 });
  await expect(page.locator("#q")).toHaveValue("Sylow");
  await expect(page.locator("#q")).toBeFocused();
  await expect(page.locator("#hits .hit").first()).toBeVisible();
  await page.getByRole("button", { name: "Close journey search" }).click();
  await expect(page).toHaveURL("/way");
  await page.getByRole("link", { name: "Find anything" }).click();
  await expect(page.locator("#q")).toBeFocused();
  await page.getByRole("link", { name: "A to Z", exact: true }).click();
  await page.locator('[data-shelf="az"]').selectOption("groups");
  await expect(page).toHaveURL(/#az-groups-/);
  const first = page.locator(".index a[href^='/atom/']").first();
  const href = await first.getAttribute("href");
  await first.click();
  await expect(page).toHaveURL(href!);
  await page.goto("/way#atom-" + href!.slice(6));
  await expect(page.locator("#pane")).toBeVisible();
  await page.locator("[data-go]").first().click();
  await expect(page).toHaveURL(/#journey$/);
  expect(errors).toEqual([]);
});

test("two subjects share progress and keep their order and rest after reload", async ({ page }) => {
  await page.goto("/way#subjects");
  for (const name of ["groups", "linear"]) await page.locator('[data-pick="subject-' + name + '"]').click();
  await page.locator("[data-together]").click();
  await page.locator('[data-order="one"]').click();
  await page.locator('[data-rest="subject-linear"]').click();
  await page.reload();
  await page.locator('[data-wake="subject-linear"]').click();
  await expect(page.locator('[data-order="one"]')).toHaveAttribute("aria-pressed", "true");
  await page.locator(".next [data-know]").first().click();
  await expect(page.locator(".bar").first()).not.toContainText(/^0 of/);
  await page.locator('[data-drop="subject-linear"]').click();
  await expect(page.locator("#main h1")).toHaveText("Groups");
  await page.getByRole("link", { name: "Read", exact: true }).click();
  await expect(page).toHaveURL(/\/read\/dev\./);
  await expect(page.locator("main.page--reading h1")).toBeVisible();
});

test("a narrow screen offers a journey by chapter", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/way");
  await expect(page.locator("#main canvas")).toBeVisible();
  await expect(page.getByRole("heading", { name: "Or start a subject from the beginning" })).toBeVisible();
  await page.locator('.tiles a[href="#subject-groups"]').click();
  await page.locator('[data-go="subject-groups"]').first().click();
  await expect(page.locator("#pane")).toBeVisible();
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
});

test("an entry outside the readings can be a goal and keeps its own progress", async ({ page }) => {
  const response = await page.request.get("/way-data.json");
  const catalogue = await response.json();
  const entry = catalogue.entries.find((e: unknown[]) => !(e[5] as number[]).length && !(e[6] as number[]).length && e[9]);
  expect(entry).toBeTruthy();
  await page.goto("/way#atom-" + entry[0]);
  await expect(page.getByText(/Some prerequisites are missing/).first()).toBeVisible();
  await page.locator("[data-go]").first().click();
  await expect(page).toHaveURL(/#journey$/);
  await expect(page.locator(".next a.btn")).toHaveAttribute("href", "/atom/" + entry[0]);
  await page.locator(".next a.btn").click();
  await expect(page).toHaveURL("/atom/" + entry[0]);
  const bar = page.getByRole("navigation", { name: "Reading controls" });
  await expect(bar).toBeAttached();
  await page.evaluate(() => scrollTo(0, document.documentElement.scrollHeight));
  await bar.getByRole("button", { name: "Mark complete" }).click();
  await page.reload();
  await expect(bar.getByRole("button", { name: "Mark complete" })).toHaveAttribute("aria-pressed", "true");
  await page.goto("/way#journey");
  await expect(page.locator(".bar")).toContainText("1 of 1");
  await expect(page.locator(".tree .stage.has")).toBeVisible();
});

test("long combined journeys and phone journeys default to the tree and can switch views", async ({ page }) => {
  await page.goto("/way#subjects");
  for (const id of ["analysis", "rings", "groups"]) await page.locator('[data-pick="subject-' + id + '"]').click();
  await page.locator("[data-together]").click();
  await expect(page.locator('[data-shape="tree"]')).toHaveAttribute("aria-pressed", "true");
  await expect(page.locator(".tree .stage").first()).toBeVisible();
  expect(await page.locator(".tree path[data-e]").count()).toBeGreaterThan(0);
  await page.setViewportSize({ width: 390, height: 844 });
  await page.locator('[data-shape="strands"]').click();
  await expect(page.locator(".strands")).toBeVisible();
  await page.locator('[data-shape="tree"]').click();
  await page.locator(".tree .stage.now").first().click();
  await expect(page.locator(".view .about .reads")).toBeVisible();
  await expect(page.getByRole("link", { name: "Read the inquiry" })).toHaveAttribute("href", /^\/inquiry\//);
  await expect(page.locator(".tree .lit").first().or(page.locator('.tree .stage[aria-pressed="true"]')).first()).toBeVisible();
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
  await page.getByRole("button", { name: "Close stage" }).click();
  await expect(page.locator(".view .about")).toHaveCount(0);
  for (const id of ["rings", "groups"]) await page.locator('[data-drop="subject-' + id + '"]').click();
  await page.locator('[data-shape="list"]').click();
  await expect(page.locator(".rails")).toBeVisible();
  await page.locator('[data-shape="tree"]').click();
  await expect(page.locator(".tree")).toBeVisible();
});

test("Close Reference returns to the opener, including from the alphabetical index", async ({ page }) => {
  await page.goto("/way");
  const open = page.getByRole("link", { name: "Find a journey" });
  const close = page.getByRole("button", { name: "Close journey search" });
  await open.focus();
  await page.keyboard.press("Enter");
  await expect(page.locator("#q")).toBeFocused();
  await page.getByRole("link", { name: "A to Z", exact: true }).click();
  await page.locator('[data-shelf="az"]').selectOption("groups");
  await expect(page).toHaveURL(/#plan-az-groups-/);
  await close.click();
  await expect(open).toBeFocused();
  await expect(page).toHaveURL("/way");
  await expect(close).toHaveCount(0);
  await page.goto("/way#reference");
  await page.locator("#q").fill("Sylow");
  await page.keyboard.press("Escape");
  await expect(page.locator("#main canvas")).toBeVisible();
  await expect(page).toHaveURL("/way");
});

test("dismissing Reference preserves a scrolled journey and its tree", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  const pane = page.locator("#pane");
  await expect(pane.locator(".stage.now")).toBeInViewport();
  const before = await pane.evaluate((el) => {
    el.scrollTop = 67;
    el.scrollLeft = 100;
    window.scrollTo(0, 170);
    return [window.scrollY, el.scrollTop, el.scrollLeft];
  });
  const search = page.getByRole("link", { name: "Find anything" });
  // A locator click auto-scrolls the sticky header's original position into view.
  const box = (await search.boundingBox())!;
  await page.mouse.click(box.x + box.width / 2, box.y + box.height / 2);
  await page.locator("#q").fill("group");
  await expect(page.getByRole("dialog", { name: "Go to" })).toBeVisible();
  await expect(page.locator("#q")).toHaveValue("group");
  await page.keyboard.press("Escape");
  await expect(search).toBeFocused();
  await expect(page).toHaveURL("/way#journey");
  await expect.poll(() => pane.evaluate((el) => [window.scrollY, el.scrollTop, el.scrollLeft])).toEqual(before);
});

test("node titles appear over a preview and the full tree without selecting a stage", async ({ page }) => {
  await page.goto("/way#subject-groups");
  const title = page.getByRole("tooltip");
  const bud = page.locator(".mini [data-node-title]").first();
  await bud.hover();
  await expect(title).toHaveText((await bud.getAttribute("data-node-title"))!);
  await page.locator('[data-go="subject-groups"]').click();
  const stage = page.locator(".stage.now");
  await stage.hover();
  await expect(title).toHaveText(await stage.locator("b").innerText());
  await expect(stage).toHaveAttribute("aria-pressed", "false");
  await page.mouse.move(5, 5);
  await expect(title).toHaveCount(0);
  await page.keyboard.press("Tab");
  await stage.focus();
  await expect(title).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(title).toHaveCount(0);
  await expect(stage).toBeFocused();
});

for (const width of [390, 1290]) {
  test(`two unfinished entries share progress and a prerequisite warning at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    const catalogue = await (await page.request.get("/way-data.json")).json();
    const entries = catalogue.entries.filter((e: unknown[]) =>
      !e[4] && !(e[5] as number[]).length && !(e[6] as number[]).length && e[9]
    ).slice(0, 2);
    expect(entries).toHaveLength(2);
    await page.addInitScript(([goal, other]) => {
      if (!localStorage.getItem("arche-next"))
        localStorage.setItem("arche-next", JSON.stringify({ v: 1, goal, journey: goal, also: [other] }));
    }, entries.map((e: string[]) => "atom:" + e[0]));
    await page.goto("/way#journey");
    const journey = page.locator("#main .journey.several");
    const warning = journey.locator(".missing");
    const progress = journey.locator(".bar");
    await expect(progress).toHaveAccessibleName("0 of 2 steps done");
    await expect(warning).toHaveCount(1);
    await expect(warning.locator("li")).toHaveCount(2);
    await journey.locator("[data-rest]").first().click();
    await expect(progress).toHaveAccessibleName("0 of 1 steps done");
    await expect(warning.locator("li")).toHaveCount(1);
    await journey.locator("[data-wake]").click();
    await expect(progress).toHaveAccessibleName("0 of 2 steps done");
    await journey.locator(".next [data-know]").click();
    await page.reload();
    await expect(progress).toHaveAccessibleName("1 of 2 steps done");
    await expect(warning.locator("li")).toHaveCount(1);
    const next = await journey.locator(".next a.btn").getAttribute("href");
    const account = page.getByRole("button", { name: "Your journey and account" });
    await account.click();
    const panel = page.getByRole("group", { name: "Journey tree" });
    await panel.locator(".stage.now").first().click();
    await expect(panel.locator(".pocket-stage a").filter({ hasText: "Next" })).toHaveAttribute("href", next!);
    await account.click();
    await expect(panel).toBeHidden();
    await journey.locator(".next [data-know]").click();
    await expect(progress).toHaveAccessibleName("2 of 2 steps done");
    await expect(warning).toHaveCount(0);
  });
}
