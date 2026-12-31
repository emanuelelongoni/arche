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
    await expect(page.locator("#main canvas[role]")).toBeVisible();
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
  await expect(page.locator("#main canvas[role]")).toBeVisible();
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
  await expect(page.locator("#main canvas[role]")).toBeVisible();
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

test("the tree shows a long line only for the stage that is pointed at or chosen", async ({ page }) => {
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  await page.emulateMedia({ reducedMotion: "reduce" });
  const tree = page.locator("#pane .tree");
  const far = tree.locator(".ways .far").first();
  await expect(far).toHaveCSS("opacity", "0");
  const stage = tree.locator(`[data-k="${(await far.getAttribute("data-e"))!.split("-")[1]}"]`);
  const before = await tree.locator("svg").first().innerHTML();
  await stage.hover();
  await expect(tree.locator(".over .far.lit").first()).toHaveCSS("opacity", "1");
  await page.mouse.move(5, 5);
  // Nothing of it stays behind.
  await expect(tree.locator(".over, .dim")).toHaveCount(0);
  expect(await tree.locator("svg").first().innerHTML()).toBe(before);
  await stage.click();
  await expect(tree.locator(".over .far.lit").first()).toHaveCSS("opacity", "1");
  await expect(page.locator(".view .about")).toContainText("Rests on");
});

test("every name fits on its card, also a long one of a goal, and a goal has a frame", async ({ page }) => {
  for (const [width, goal] of [[1440, "subject-groups"], [320, "subject-groups"], [1440, "reading-108"], [320, "reading-108"], [390, "reading-0"], [1440, "reading-294"], [320, "reading-294"], [390, "question-sylow"]] as const) {
    await page.setViewportSize({ width, height: 844 });
    await page.goto(`/way#to-${goal}`);
    await expect(page.locator(".tree .stage").first()).toBeVisible();
    const cut = await page.locator(".tree .stage").evaluateAll((l) => l.filter((e) => e.scrollHeight > e.clientHeight + 1 || e.scrollWidth > e.clientWidth + 1).map((e) => e.textContent));
    expect(cut, `${goal} at ${width}`).toEqual([]);
    // No word loses a letter to the next line.
    const split = await page.locator(".tree .stage b").evaluateAll((l) => l.flatMap((b) => [...b.childNodes].filter((n) => n.nodeType === 3).flatMap((n) => [...n.textContent!.matchAll(/[\p{L}]+/gu)].filter((w) => {
      const r = document.createRange();
      r.setStart(n, w.index);
      r.setEnd(n, w.index + w[0].length);
      return new Set([...r.getClientRects()].map((x) => Math.round(x.top))).size > 1;
    }).map((w) => w[0]))));
    expect(split, `${goal} at ${width}`).toEqual([]);
    const top = page.locator(".tree .stage.goal");
    if (await top.count()) await expect(top.first()).toHaveCSS("border-top-width", "2px");
  }
});

test("the overview shows every stage without its name, and a leaf leads to its card", async ({ page }) => {
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  const cards = await page.locator("#pane .stage").count();
  await page.getByRole("button", { name: "Overview" }).click();
  const buds = page.locator(".whole [data-k]");
  await expect(buds).toHaveCount(cards);
  // One stop for the Tab key, and arrows from there.
  await expect(page.locator('.whole [tabindex="0"]')).toHaveCount(1);
  await page.locator('.whole [tabindex="0"]').focus();
  await page.keyboard.press("Home");
  for (let i = 0; i < 3; i++) await page.keyboard.press("ArrowUp");
  await expect(buds.nth(3)).toBeFocused();
  const title = (await buds.nth(3).getAttribute("data-node-title"))!;
  await page.keyboard.press("Enter");
  await expect(page.locator('[data-shape="tree"]')).toHaveAttribute("aria-pressed", "true");
  const card = page.locator('#pane .stage[aria-pressed="true"]');
  await expect(card).toHaveAttribute("data-node-title", title);
  await expect(card).toBeInViewport();
  await expect(page.locator(".view .about")).toBeVisible();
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
  await expect(page.locator("#main canvas[role]")).toBeVisible();
  await expect(page).toHaveURL("/way");
});

test("dismissing Reference preserves a scrolled journey and its tree", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  await page.emulateMedia({ reducedMotion: "reduce" });
  const now = page.locator("#pane .stage.now");
  await page.getByRole("button", { name: "The way up" }).click();
  await expect(now).toBeInViewport();
  await expect(now).toBeFocused();
  const before = await page.evaluate(() => {
    window.scrollBy(0, -170);
    return window.scrollY;
  });
  expect(before).toBeGreaterThan(300);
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
  await expect.poll(() => page.evaluate(() => window.scrollY)).toBe(before);
});

test("node titles appear over a preview and the full tree without selecting a stage", async ({ page }) => {
  await page.goto("/way#subject-groups");
  const title = page.getByRole("tooltip");
  const bud = page.locator(".mini [data-node-title]").first();
  await bud.hover();
  await expect(title).toHaveText((await bud.getAttribute("data-node-title"))!);
  await page.locator('[data-go="subject-groups"]').click();
  const stage = page.locator(".stage.now");
  // A label goes when the page moves, so the stage is brought into view first.
  await stage.scrollIntoViewIfNeeded();
  await page.evaluate(() => new Promise(requestAnimationFrame));
  await stage.hover();
  await expect(title).toHaveText(await stage.locator("b").innerText());
  await expect(stage).toHaveAttribute("aria-pressed", "false");
  await page.mouse.move(5, 5);
  await expect(title).toHaveCount(0);
  await page.keyboard.press("Tab");
  await stage.evaluate((el: HTMLElement) => el.focus({ preventScroll: true }));
  await expect(title).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(title).toHaveCount(0);
  await expect(stage).toBeFocused();
});

test("the land has the light of the reader's hour and no buttons for it", async ({ page }) => {
  // The sea in the corner at the bottom left, from dark to light.
  const bright = () =>
    page.locator("#demo .ground").evaluate((c: HTMLCanvasElement) => {
      const d = c.getContext("2d")!.getImageData(0, c.height - 20, 40, 10).data;
      return d[0] + d[1] + d[2];
    });
  await page.clock.install({ time: new Date(2026, 11, 31, 20, 59, 30) });
  await page.goto("/way");
  const html = page.locator("html");
  await expect(html).toHaveAttribute("data-light", "evening");
  await expect(page.locator("#demo .ground")).toBeVisible();
  await expect(page.getByRole("group", { name: "Light" })).toHaveCount(0);
  await page.clock.runFor(3000);
  const evening = await bright();
  await page.clock.runFor(60_000);
  await expect(html).toHaveAttribute("data-light", "night");
  await page.clock.runFor(3000);
  expect(await bright()).toBeLessThan(evening * 0.8);
});

test("the land is walked with the keyboard", async ({ page }) => {
  await page.goto("/way");
  await page.locator("#demo canvas[role]").focus();
  await page.keyboard.press("ArrowDown");
  await page.keyboard.press("Enter");
  await expect(page.locator(".where .crumb b")).not.toBeEmpty();
  await expect(page.locator(".where .up")).toHaveAccessibleName("Back to The whole library");
  await page.keyboard.press("-");
  await expect(page.locator(".where .crumb")).toHaveCount(0);
});

test("the account page shows a reader's own country, ways and words", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/account");
  await expect(page.getByLabel("Your email address")).toBeVisible();
  // Somebody who has not begun has no country yet.
  await expect(page.getByRole("heading", { name: "Your country" })).toHaveCount(0);
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  await page.locator(".next [data-know]").first().click();
  await page.goto("/account");
  const country = page.getByRole("heading", { name: "Your country" });
  await expect(country).toBeVisible();
  await expect(page.locator(".scene--yours")).toContainText("1 step behind you, in 1 subject");
  await expect(page.locator(".own__ways li").first()).toContainText("1 of");
  // Before signing in, signing in comes first.
  const above = async (a: string, b: string) => (await page.locator(a).boundingBox())!.y < (await page.locator(b).boundingBox())!.y;
  expect(await above(".page--account", ".scene--yours")).toBe(true);
  await signIn(page, "country");
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  await page.locator(".next [data-know]").first().click();
  await page.goto("/account");
  await expect(country).toBeVisible();
  expect(await above(".scene--yours", ".page--account")).toBe(true);
  await expect(page.getByRole("button", { name: "Sign out" })).toBeVisible();
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
  await page.locator(".own__ways a").first().click();
  await expect(page).toHaveURL(/\/way#journey$/);
});

test("a goal of another build is kept, but never leads the journey", async ({ page }) => {
  const saved = () => page.evaluate(() => JSON.parse(localStorage.getItem("arche-next")!));
  await page.goto("/way");
  await page.evaluate(() => localStorage.setItem("arche-next", JSON.stringify({ v: 1, goal: "all", journey: null, also: ["subject:of-another-build"], rest: [], says: {} })));
  await page.goto("/way#subjects");
  await page.reload();
  await page.locator('[data-go="subject-groups"]').click();
  await expect.poll(async () => (await saved()).goal).toBe("subject:groups");
  // "Study everything" gives way to a journey, as it always did. What this build does not know stays.
  expect((await saved()).also).toEqual(["subject:of-another-build"]);
  await page.getByText("Manage", { exact: true }).click();
  await page.getByRole("button", { name: "Leave this journey" }).click();
  await expect.poll(async () => (await saved()).goal).toBeNull();
  await page.getByRole("link", { name: "Find anything" }).click();
  await page.locator("#q").fill("Analysis");
  await page.getByRole("button", { name: "Add Analysis to your journey" }).first().click();
  await expect.poll(async () => (await saved()).goal).toBe("subject:analysis");
  expect((await saved()).also).toEqual(["subject:of-another-build"]);
});

test("Escape closes a stage, and an emptied country leaves the account page", async ({ page, context }) => {
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-groups"]').click();
  await page.getByRole("button", { name: "The way up" }).click();
  const stage = page.locator(".stage.now");
  await expect(stage).toBeFocused();
  await page.keyboard.press("Enter");
  await expect(page.locator(".sheet-over")).toBeFocused();
  await page.keyboard.press("Escape");
  await expect(page.locator(".sheet-over")).toHaveCount(0);
  await expect(stage).toBeFocused();
  const account = await context.newPage();
  await account.goto("/account");
  await expect(account.getByRole("heading", { name: "Your country" })).toBeVisible();
  await page.getByText("Manage", { exact: true }).click();
  await page.getByRole("button", { name: "Leave this journey" }).click();
  await expect(account.getByRole("heading", { name: "Your country" })).toHaveCount(0);
});
