import { expect, test, type Page } from "@playwright/test";
import { same, signIn } from "./account";

const selector = (page: Page) => page.getByRole("link", { name: "Find a journey" });
const hits = (page: Page) => page.locator("#hits li");
const preview = (page: Page) => page.locator(".journey.preview");
const tree = (page: Page) => page.locator("#pane .tree .stage");

for (const width of [390, 1440]) {
  test(`the journey selector previews Analysis and the plus starts the full course at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    const home = width === 390 ? "/" : "/way";
    if (home === "/") {
      await signIn(page, "choose-analysis-" + Date.now());
      await same(page);
      await page.getByRole("link", { name: "Archē, to the front page" }).click();
    } else await page.goto(home);
    await selector(page).click();
    const box = page.getByRole("searchbox", { name: "Find a journey" });
    await expect(box).toBeFocused();
    await box.fill("Analysis");
    const first = hits(page).first();
    await expect(first.getByRole("link")).toHaveAttribute("href", "#to-subject-analysis", { timeout: 20000 });
    await expect(first).toContainText(/Subject · \d{2,} steps/);
    const count = (await first.locator("small").innerText()).split(" · ").at(-1)!;
    if (width === 390) await first.getByRole("link").tap();
    else await box.press("Enter");
    await expect(page).toHaveURL(home + "#to-subject-analysis");
    await expect(preview(page).locator("h1")).toHaveText("Analysis");
    await expect(preview(page).locator("[data-go]")).toHaveText("Start this journey");
    await expect(preview(page).locator(".bar")).toContainText("0 of " + count);
    await expect(page.getByRole("dialog")).toHaveCount(0);
    expect(await tree(page).count()).toBeGreaterThan(8);
    await preview(page).getByRole("button", { name: "The way up" }).click();
    await expect(preview(page).locator(".stage.now")).toBeInViewport();
    await preview(page).getByRole("button", { name: "Back to results" }).click();
    await expect(box).toHaveValue("Analysis");
    const add = first.getByRole("button", { name: "Add Analysis to your journey" });
    if (width === 390) await add.tap();
    else await add.click();
    await expect(page).toHaveURL(home + "#journey");
    await expect(page.locator("#main h1")).toHaveText("Analysis");
    await expect(preview(page)).toHaveCount(0);
    await expect(page.locator(".bar")).toContainText("0 of " + count);
    await expect(page.locator(".stage.now")).toBeVisible();
    await page.goBack();
    await expect(box).toHaveValue("Analysis");
    await expect(hits(page).first().getByRole("button")).toBeDisabled();
    await page.goForward();
    await expect(page.getByRole("dialog")).toHaveCount(0);
    const read = page.locator(".next a.btn");
    await expect(read).toHaveAttribute("href", /^\/(read|inquiry)\//);
    await page.locator(".next [data-know]").click();
    await expect(page.locator(".bar")).toContainText("1 of " + count);
    const next = await read.getAttribute("href");
    await page.reload();
    await expect(page.locator(".bar")).toContainText("1 of " + count);
    await expect(read).toHaveAttribute("href", next!);
    await page.getByRole("link", { name: "What next?", exact: true }).click();
    await expect(page.locator("[data-journey] h2 a")).toHaveAttribute("href", next!);
  });
}

test("a former one-page subject save resolves to the same tree and preserves progress and resting goals", async ({ page }) => {
  await page.goto("/way#subjects");
  await page.locator('[data-go="subject-analysis"]').click();
  await page.locator(".next [data-know]").click();
  const next = await page.locator(".next h2 a").getAttribute("href");
  const count = await tree(page).count();
  await page.evaluate(() => {
    const s = JSON.parse(localStorage.getItem("arche-next")!);
    s.goal = s.journey = "page:/library#ana";
    s.places = { "/library#ana": { title: "Analysis", kind: "Subject" }, "/library#grp": { title: "Group theory", kind: "Subject" } };
    localStorage.setItem("arche-next", JSON.stringify(s));
  });
  await page.reload();
  await expect(page.locator("#main h1")).toHaveText("Analysis");
  await expect(tree(page)).toHaveCount(count);
  await expect(page.locator(".next h2 a")).toHaveAttribute("href", next!);
  await expect(page.locator(".bar")).toContainText("1 of ");
  await page.evaluate(() => {
    const s = JSON.parse(localStorage.getItem("arche-next")!);
    s.also = ["page:/library#grp", "subject:analysis"];
    s.rest = ["page:/library#grp"];
    localStorage.setItem("arche-next", JSON.stringify(s));
  });
  await page.reload();
  await expect(page.locator(".lanes > li")).toHaveCount(2);
  await expect(page.locator(".lanes > li").last()).toContainText("Resting");
  await expect(page.locator(".next h2 a")).toHaveAttribute("href", next!);
  await page.locator('[data-wake="subject-groups"]').click();
  const saved = await page.evaluate(() => JSON.parse(localStorage.getItem("arche-next")!));
  expect([saved.goal, saved.journey, saved.also, saved.rest]).toEqual(["subject:analysis", "subject:analysis", ["subject:groups"], []]);
});

test("Reference replaces the library landing page and the site search still opens its subjects directly", async ({ page }) => {
  await page.goto("/library");
  const shelf = page.locator("main .shelf");
  await expect(shelf.locator("h1")).toHaveText("Reference");
  await expect(page.locator("main h1")).toHaveCount(1);
  await expect(page.locator("main input, .viewbar, .subjects, .subject")).toHaveCount(0);
  await expect(shelf.locator("option")).not.toContainText(["Chemistry"]);
  await page.getByRole("link", { name: "Find anything" }).click();
  await page.getByRole("searchbox").fill("analysis");
  const first = hits(page).first().getByRole("link");
  await expect(first).toHaveAttribute("href", "/library#ana");
  await first.click();
  await expect(page).toHaveURL("/library#ana");
  await expect(page.getByRole("dialog")).toHaveCount(0);
  await expect(shelf.locator("select")).toHaveValue("analysis");
  await expect(page.getByRole("heading", { name: "Analysis", exact: true })).toBeVisible();
  await expect(page.getByRole("button", { name: "Add Analysis to your journey" })).toBeVisible();
  await page.reload();
  await expect(shelf.locator("select")).toHaveValue("analysis");
  await expect(shelf.locator("h1")).toBeInViewport();
  await expect(page.getByRole("heading", { name: "Analysis", exact: true })).toBeInViewport();
  await shelf.getByRole("link", { name: "A to Z" }).click();
  await expect(page).toHaveURL(/\/library#az-analysis-/);
  const a = page.locator(".index a[href^='/atom/']").first();
  const href = await a.getAttribute("href");
  await a.click();
  await expect(page).toHaveURL(href!);
  await page.goBack();
  await expect(shelf.locator("select")).toHaveValue("analysis");
  await page.goBack();
  await expect(page).toHaveURL("/library#ana");
  await expect(shelf.locator('[data-shelf="themes"]')).toHaveValue("analysis");
  await expect(page.getByRole("navigation", { name: "Reading controls" })).toHaveCount(0);
  await page.goto("/way");
  await expect(selector(page)).toBeVisible();
});

test("planner results for a text, inquiry chapter and theorem preview the same paths the plus saves", async ({ page }) => {
  await page.goto("/way");
  for (const [q, href] of [
    ["every order once", "#work-treatise/bells"],
    ["a hundred cuts", "#work-inquiry/polytopes/1"],
    ["Lagrange theorem", "#atom-grp.cosets.lagrange"],
  ]) {
    await selector(page).click();
    await page.getByRole("searchbox").fill(q);
    const link = page.locator(`#hits a[href="${href}"]`);
    await expect(link).toBeVisible();
    await link.click();
    await expect(page).toHaveURL("/way" + href);
    await expect(preview(page)).toBeVisible();
    await expect(tree(page).first()).toBeVisible();
    const title = await preview(page).locator("h1").innerText();
    await page.goBack();
    await expect(page.getByRole("searchbox")).toHaveValue(q);
    await link.locator("..").getByRole("button").click();
    await expect(page).toHaveURL("/way#journey");
    await expect(page.locator("#main h1")).toHaveText(title);
    await expect(tree(page).first()).toBeVisible();
    await page.getByText("Manage", { exact: true }).click();
    await page.getByRole("button", { name: "Leave this journey" }).click();
    await expect(selector(page)).toBeVisible();
  }
});

for (const mode of ["no JavaScript", "a failed catalogue request"]) {
  test(`Reference still links to the families with ${mode}`, async ({ browser, baseURL }) => {
    const page = await browser.newPage({ baseURL, javaScriptEnabled: mode !== "no JavaScript", serviceWorkers: "block" });
    try {
      if (mode !== "no JavaScript") await page.route("**/way-data.json*", (r) => r.abort());
      await page.goto("/library#ana");
      await expect(page.locator("main h1")).toHaveText("Reference");
      await expect(page.locator("main .draft")).toBeVisible();
      await expect(page.locator('a[href^="/family/chem-"], a[href^="/family/phys-"]')).toHaveCount(0);
      await page.locator('[data-subject="analysis"] summary').click();
      const link = page.locator('[data-subject="analysis"] a[href^="/family/ana-"]').first();
      const href = await link.getAttribute("href");
      await link.click();
      await expect(page).toHaveURL(href!);
      await expect(page.locator('main a[href^="/atom/"]').first()).toBeVisible();
    } finally {
      await page.close();
    }
  });
}

for (const width of [390, 1290]) {
  test(`combined entry goals count each step and warn only about active gaps at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 844 });
    const bar = page.locator("#main .bar");
    // This entry has no list of prerequisites on purpose; see item 7 of library/PREREQUISITES.md.
    await page.goto("/way#atom-grp.series.minimal-normal-subgroups-commute");
    await expect(bar).toContainText("0 of 1");
    await page.locator(".preview [data-go]").click();
    await expect(page.locator(".journey.preview")).toHaveCount(0);
    await page.goto("/way#atom-grp.foundations.operation");
    await page.getByRole("button", { name: "Study it beside the rest" }).click();
    const gaps = page.locator("#main .missing");
    await expect(bar).toContainText("0 of 2");
    await expect(gaps).toHaveCount(1);
    const first = page.locator(".lanes > li").first();
    await first.locator("[data-rest]").click();
    await expect(bar).toContainText("0 of 1");
    await expect(gaps).toHaveCount(0);
    await first.locator("[data-wake]").click();
    await expect(gaps).toHaveCount(1);
    await page.locator(".next [data-know]").click();
    await expect(bar).toContainText("1 of 2");
    await page.locator(".next [data-know]").click();
    await expect(bar).toContainText("2 of 2");
    await expect(gaps).toHaveCount(0);
    await page.reload();
    await expect(bar).toContainText("2 of 2");
    await expect(gaps).toHaveCount(0);
  });
}
