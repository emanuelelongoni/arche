import { readFileSync } from "node:fs";
import path from "node:path";
import { expect, test, type Page } from "@playwright/test";
import { parse } from "yaml";

const root = path.join(import.meta.dirname, "..", "..", "..");
const placement = parse(readFileSync(path.join(root, "library/placement/groups.yaml"), "utf8")).readings as Record<string, { drill?: string; check?: string; needs?: string[] }[]>;
const log = (page: Page) => page.evaluate(() => (JSON.parse(localStorage.getItem("arche-drills") ?? '{"log":[]}') as { log: { drill: string; result: string; by?: string; p?: number; at: number }[] }).log);
const begin = async (page: Page, step: number, without: string[] = []) => {
  await page.goto("/next");
  await page.locator('input[name="from"]').nth(step).check();
  for (const w of without) await page.getByRole("checkbox", { name: w }).uncheck();
  await page.getByRole("button", { name: "Begin", exact: true }).click();
};
const heading = /^Question (\d+), of 16/;
/** Says "Not sure" until the placement is over. */
async function unsure(page: Page) {
  for (let i = 1; i <= 17; i++) {
    const next = page.getByText(new RegExp(`^Question ${i}, of 16`));
    await expect(next.or(page.locator(".next__offers").first())).toBeVisible();
    if (!(await next.isVisible())) return i - 1;
    await page.getByRole("button", { name: "Not sure", exact: true }).click();
  }
  throw new Error("The questions do not end.");
}

for (const width of [1280, 390])
  test(`somebody who is sure of nothing is sent to the beginning (${width})`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    await page.setViewportSize({ width, height: 900 });
    await begin(page, 0);
    await expect(page.getByText(heading)).toBeVisible();
    const n = await unsure(page);
    expect(n).toBeGreaterThanOrEqual(6);
    expect((await log(page)).every((l) => l.by === "next" && l.result === "helped" && l.p! > 0 && l.p! < 1)).toBe(true);
    await expect(page.locator("[data-first] .next__title")).toHaveAttribute("href", /group-laws|grp\.foundations/);
    // All readings and the reader's answers; other proposals may stand in a third list.
    for (const text of [/^All \d+ readings/, /^Your answers to the \d+ questions/]) await expect(page.locator(".next__all > summary", { hasText: text })).toHaveCount(1);
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    // The answers, with explanations, are there at the end and not before.
    await page.getByText("with explanations").click();
    await expect(page.locator(".next__shown .drill__after")).toHaveCount(n);
    expect(await page.locator(".katex-error").count()).toBe(0);
    // It is remembered, and the desk says the same.
    const first = await page.locator("[data-first] .next__title").getAttribute("href");
    await page.reload();
    await expect(page.locator("[data-first] .next__title")).toHaveAttribute("href", first!);
    await page.goto("/desk");
    await expect(page.locator(`.next__line a[href="${first}"]`)).toBeVisible();
    expect(errors).toEqual([]);
  });

test("nothing is said about an answer during the questions, and one may stop", async ({ page }) => {
  await begin(page, 2);
  const drill = page.locator(".drill");
  await expect(drill).toBeVisible();
  // The question is drawn a moment after its frame; until then there is nothing to count.
  await expect(drill.locator("input, .drill__opts button").first()).toBeVisible();
  if (await drill.locator("input").count()) for (const i of await drill.locator("input").all()) await i.fill("1");
  else await drill.locator(".drill__opts button").first().click();
  await page.getByRole("button", { name: "Answer", exact: true }).click();
  await expect(page.getByText(/^Question 2, of 16/)).toBeVisible();
  await expect(page.locator(".drill__after")).toHaveCount(0);
  await page.getByRole("button", { name: "Stop here" }).click();
  await expect(page.locator("[data-first] .next__title")).toBeVisible();
});

test("a question is not asked of somebody who lacks what it uses", async ({ page }) => {
  await begin(page, 3, ["Permutations", "Remainders", "Matrices"]);
  await unsure(page);
  const asked = (await log(page)).map((l) => l.drill);
  const uses = new Map(Object.values(placement).flat().map((q) => [q.check ?? q.drill!, q.needs ?? []]));
  expect(asked.length).toBeGreaterThan(3);
  for (const a of asked) expect(uses.get(a), a).toEqual([]);
});

test("what the reader says about themselves counts, and so does what they want to reach", async ({ page }) => {
  await page.goto("/next");
  await page.locator('input[name="from"]').nth(1).check();
  await page.getByRole("button", { name: "Propose something without questions" }).click();
  const first = page.locator("[data-first] .next__title");
  const before = await first.getAttribute("href");
  await page.locator("[data-first]").getByRole("button", { name: "I know this" }).click();
  await expect(first).not.toHaveAttribute("href", before!);
  const second = await first.getAttribute("href");
  await page.locator("[data-first]").getByRole("button", { name: "Not this week" }).click();
  await expect(first).not.toHaveAttribute("href", second!);
  await page.locator(".next__goal select").selectOption("sylow");
  await expect(page.locator("[data-first] .why")).toContainText("It is on the way to");
  // Each thing said carries its time.
  const said = await page.evaluate(() => JSON.parse(localStorage.getItem("arche-next")!) as { set: Record<string, number> });
  expect(Object.keys(said.set).sort()).toEqual(["from", "goal", "later", "says"]);
});

test("what was answered some time ago comes back, with a question not asked last", async ({ page }) => {
  await page.goto("/next");
  await page.evaluate(() => {
    const at = Date.now() - 4 * 86_400_000;
    const log = ["placement/which-are-groups", "placement/what-always-holds"].map((drill, i) => ({ drill, result: "right", given: null, at: at + i, by: "next" }));
    localStorage.setItem("arche-drills", JSON.stringify({ v: 1, piles: {}, met: {}, log }));
    localStorage.setItem("arche-next", JSON.stringify({ v: 1, from: 0.33, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null }));
  });
  await page.reload();
  const back = page.locator("section", { has: page.getByRole("heading", { name: "Keep" }) });
  await expect(back.locator("li")).toHaveCount(2);
  await back.getByRole("button", { name: "Ask me" }).first().click();
  await back.getByRole("button", { name: "Show me" }).click();
  await expect(back.locator(".drill__after")).toBeVisible();
  const last = (await log(page)).at(-1)!;
  expect(last.drill).toBe("placement/undo-in-the-right-order");
  await back.getByRole("button", { name: "Close" }).click();
  await expect(back.locator("li")).toHaveCount(1);
});

test("an exercise answered in a reading is kept once", async ({ page }) => {
  await page.goto("/read/dev.grp.homs.kernel.which-subgroups");
  const drill = page.locator(".drill", { has: page.locator("input") }).first();
  // The question is drawn a moment after its frame.
  await expect(drill.locator("input").first()).toBeVisible();
  for (const i of await drill.locator("input").all()) await i.fill("1");
  await drill.getByRole("button", { name: "Check", exact: true }).click();
  // The first try stands: there is nothing left to press.
  await expect(drill.getByRole("button", { name: "Check", exact: true })).toHaveCount(0);
  await page.reload();
  const l = await log(page);
  expect(l).toHaveLength(1);
  expect(l[0].drill).toMatch(/^dev\.grp\.homs\.kernel\.which-subgroups\//);
  expect(l[0].by).toBeUndefined();
});

for (const width of [1280, 390])
  test(`somebody who has come far is offered a step deeper and one into another subject (${width})`, async ({ page }) => {
    await page.setViewportSize({ width, height: 900 });
    await page.goto("/next");
    await page.locator('input[name="from"]').nth(0).check();
    await page.getByRole("button", { name: "Propose something without questions" }).click();
    await expect(page.locator("[data-first] .next__title")).toBeVisible();
    // A beginner is not sent away from the beginning.
    await expect(page.locator(".next__step")).toHaveCount(0);
    await page.getByRole("button", { name: /^Ask me/ }).last().click();
    await page.locator('input[name="from"]').nth(3).check();
    await page.getByRole("button", { name: "Propose something without questions" }).click();
    for (const kind of ["deepen", "expand"]) {
      const step = page.locator(`.next__step[data-kind="${kind}"]`);
      const title = step.locator(".next__title");
      const before = await title.getAttribute("href");
      expect((await page.request.get(before!)).status(), before!).toBe(200);
      await expect(step.locator(".why")).toContainText("It starts from");
      // What the reader knows makes room for the next.
      await step.getByRole("button", { name: "I know this" }).click();
      await expect(title).not.toHaveAttribute("href", before!);
      await page.reload();
      await expect(title).not.toHaveAttribute("href", before!);
    }
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    expect(await page.locator(".katex-error").count()).toBe(0);
  });

const fixedCoset = "grp.sylow.containment.proof-fixed-coset";
const enlarge = "grp.sylow.containment.proof-enlarge-then-conjugate";
const proofs = (page: Page) => page.locator(".route").evaluateAll((all) => all.map((x) => x.id));
/** Somebody who has what the second proof needs, with everything below it, and not what the first one needs. */
const reads = async (page: Page) => {
  const { readings } = (await (await page.request.get("/next/known")).json()) as { readings: { id: string; needs: number[] }[] };
  const has = new Set<string>();
  const add = (r: { id: string; needs: number[] }) => {
    has.add(r.id);
    r.needs.forEach((i) => add(readings[i]));
  };
  for (const id of ["fibres/equal-cosets", "coset-actions/every-transitive-action", "fixed-points/congruence", "sylow/existence"]) add(readings.find((r) => r.id === id)!);
  const says = Object.fromEntries([...[...has].map((r) => [r, { has: true, at: 1 }]), ["sylow/conjugacy", { has: false, at: 1 }]]);
  const text = JSON.stringify({ v: 1, from: 0.7, lacks: [], began: null, ended: null, says, later: {}, goal: null, set: {} });
  await page.addInitScript((t) => localStorage.setItem("arche-next", t), text);
};

for (const width of [1280, 390])
  test(`a theorem begins with the proof the reader has the means for (${width})`, async ({ page }) => {
    await page.setViewportSize({ width, height: 900 });
    await reads(page);
    await page.goto("/atom/grp.sylow.containment");
    await expect(page.locator(".route__ready")).toHaveCount(1);
    expect(await proofs(page)).toEqual([fixedCoset, enlarge]);
    await expect(page.locator(".route").first().locator("> summary")).toContainText("You seem to have what it needs");
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    await page.locator(".route > summary").last().click();
    await expect(page.locator(".route").last()).toHaveAttribute("open", "");
  });

test("whoever has not been at /next sees the proofs as they are listed, and so does whoever was sent to one", async ({ page, browser }) => {
  let asked = 0;
  page.on("request", (r) => void (r.url().endsWith("/next/known") && asked++));
  await page.goto("/atom/grp.sylow.containment", { waitUntil: "networkidle" });
  expect(await proofs(page)).toEqual([enlarge, fixedCoset]);
  await expect(page.locator(".route__ready")).toHaveCount(0);
  expect(asked).toBe(0);
  const sent = await (await browser.newContext({ baseURL: new URL(page.url()).origin })).newPage();
  await reads(sent);
  await sent.goto(`/atom/grp.sylow.containment#${enlarge}`, { waitUntil: "networkidle" });
  expect(await proofs(sent)).toEqual([enlarge, fixedCoset]);
});
