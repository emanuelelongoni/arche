import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { expect, test, type Page } from "@playwright/test";
import { parse } from "yaml";

const root = path.join(import.meta.dirname, "..", "..", "..");
const folder = path.join(root, "library/placement");
const placement = Object.assign({}, ...readdirSync(folder).filter((f) => f.endsWith(".yaml")).map((f) => parse(readFileSync(path.join(folder, f), "utf8")).readings)) as Record<string, { drill?: string; check?: string; needs?: string[] }[]>;
const log = (page: Page) => page.evaluate(() => (JSON.parse(localStorage.getItem("arche-drills") ?? '{"log":[]}') as { log: { drill: string; result: string; by?: string; p?: number; at: number }[] }).log);
/** Says how far one has come with groups, from 0 to 3, and which of the things that questions use one lacks. */
const tell = async (page: Page, step: number, without: string[] = []) => {
  await page.goto("/next");
  await page.getByLabel("How far in Groups").selectOption(String(step));
  if (without.length) await page.getByText("What the questions may use").click();
  for (const w of without) await page.getByRole("checkbox", { name: w }).uncheck();
};
const begin = async (page: Page, step: number, without?: string[]) => {
  await tell(page, step, without);
  await page.getByRole("button", { name: "Begin", exact: true }).click();
};
const session = (page: Page) => page.locator(".next__plan");
/** Says "Not sure" until the questions are over, and tells how many there were. */
async function unsure(page: Page) {
  for (let i = 1; i <= 25; i++) {
    const next = page.getByText(new RegExp(`^Question ${i}, of \\d+`));
    await expect(next.or(session(page))).toBeVisible();
    if (!(await next.isVisible())) return i - 1;
    await page.getByRole("button", { name: "Not sure", exact: true }).click();
  }
  throw new Error("The questions do not end.");
}
/** Somebody who answered long ago, and has written nothing else down. */
const before = async (page: Page, log: { drill: string; result?: string; days: number; by?: "next" }[], said: object = {}) => {
  await page.goto("/next");
  await page.evaluate(
    ([l, s]) => {
      const at = (days: number, i: number) => Date.now() - days * 86_400_000 + i;
      localStorage.setItem("arche-drills", JSON.stringify({ v: 1, piles: {}, met: {}, log: (l as { drill: string; result?: string; days: number; by?: string }[]).map(({ days, ...x }, i) => ({ result: "right", given: null, ...x, at: at(days, i) })) }));
      localStorage.setItem("arche-next", JSON.stringify({ v: 1, from: 0.33, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, ...(s as object) }));
    },
    [log, said] as const,
  );
  await page.reload();
};

for (const width of [1280, 390])
  test(`somebody who is sure of nothing is sent to the beginning (${width})`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    await page.setViewportSize({ width, height: 900 });
    await begin(page, 0);
    await expect(page.getByText(/^Question 1, of \d+/)).toBeVisible();
    const n = await unsure(page);
    expect(n).toBeGreaterThanOrEqual(6);
    expect((await log(page)).every((l) => l.by === "next" && l.result === "helped" && l.p! > 0 && l.p! < 1)).toBe(true);
    await expect(page.locator("[data-first] .next__title")).toHaveAttribute("href", /^\/read\//);
    await expect(page.locator(".next__found")).toContainText("Nothing seems to be there for certain yet");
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
  await expect(page.getByText(/^Question 2, of \d+/)).toBeVisible();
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
  await tell(page, 1);
  await page.getByRole("button", { name: "Propose something without questions" }).click();
  const first = page.locator("[data-first] .next__title");
  const before = await first.getAttribute("href");
  await page.locator("[data-first]").getByRole("button", { name: "I know this" }).click();
  await expect(first).not.toHaveAttribute("href", before!);
  const second = await first.getAttribute("href");
  await page.locator("[data-first]").getByRole("button", { name: "Not this week" }).click();
  await expect(first).not.toHaveAttribute("href", second!);
  await page.getByRole("link", { name: "Choose another goal" }).click();
  await page.getByText("All goals: ideas").click();
  await page.getByRole("button", { name: "Sylow subgroups", exact: true }).click();
  await page.getByRole("link", { name: "What to do now" }).click();
  await expect(page.locator("[data-first] .why")).toContainText("It is on the way to");
  // Each thing said carries its time.
  const said = await page.evaluate(() => JSON.parse(localStorage.getItem("arche-next")!) as { set: Record<string, number> });
  expect(Object.keys(said.set).sort()).toEqual(["far", "goal", "later", "says", "scope", "stretch"]);
});

for (const width of [1280, 390])
  test(`a path has stations with reasons, and three ways to go (${width})`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    await page.setViewportSize({ width, height: 900 });
    await page.goto("/next/path");
    const offers = page.locator(".next__offers > li");
    await expect(offers).toHaveCount(4);
    // What one knows from elsewhere changes the offers.
    const before = await offers.allTextContents();
    await page.getByRole("checkbox", { name: "Programming" }).check();
    await expect.poll(() => offers.allTextContents()).not.toEqual(before);
    await page.getByText("All goals: ideas").click();
    await page.getByRole("button", { name: "Filling the gaps" }).click();
    const stations = page.locator(".path > li");
    await expect(page.locator('.path > [data-state="now"]')).toHaveCount(1);
    const n = await stations.count();
    expect(n).toBeGreaterThanOrEqual(5);
    expect(n).toBeLessThanOrEqual(9);
    for (const x of await stations.all()) expect((await x.locator("p").first().innerText()).length).toBeGreaterThan(20);
    await page.getByRole("button", { name: "From the ground up" }).click();
    await expect(page.getByRole("button", { name: "From the ground up" })).toHaveAttribute("aria-pressed", "true");
    // What one says one knows is taken off the way.
    const now = page.locator('.path > [data-state="now"]');
    const first = await now.getByRole("link").first().getAttribute("href");
    await now.locator("summary").click();
    await now.getByRole("button", { name: "I know this" }).first().click();
    await expect(now.getByRole("link").first()).not.toHaveAttribute("href", first!);
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    // The same way is on the page for today, and begins with the same reading.
    const next = await now.getByRole("link").first().getAttribute("href");
    await page.getByRole("link", { name: "What to do now" }).click();
    await page.getByRole("button", { name: "Propose something without questions" }).click();
    await expect(page.locator('.weeks__steps [data-state="now"] a')).toHaveAttribute("href", next!);
    await expect(page.locator(".weeks__parts > li").first()).toContainText("First");
    await expect(page.locator("[data-first] .next__title")).toHaveAttribute("href", next!);
    expect(errors).toEqual([]);
  });

for (const width of [1280, 390])
  test(`from scratch: a goal for the next weeks at once, in parts, and progress in it (${width})`, async ({ page }) => {
    const errors: string[] = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    await page.setViewportSize({ width, height: 900 });
    await page.goto("/next");
    await page.getByRole("button", { name: "Begin from scratch" }).click();
    const weeks = page.getByRole("region", { name: "Your goal for the next weeks" });
    await expect(weeks.locator(".weeks__parts > li")).toHaveCount(4);
    for (const role of ["Mainly, in", "Further on from there, in", "Close to it, in", "Far from it, in"]) await expect(weeks.getByText(role)).toHaveCount(1);
    await expect(weeks.getByText(/^0 of \d+ readings done/)).toBeVisible();
    // No questions first, and what comes now is a reading of the goal.
    await expect(page.locator('.next__plan [data-kind="assess"]')).toHaveCount(0);
    const now = weeks.locator('.weeks__steps [data-state="now"] a');
    expect(await page.locator("[data-first] .next__title").getAttribute("href")).toBe(await now.getAttribute("href"));
    // The goal stays while one goes on in it.
    const parts = await weeks.locator(".weeks__parts h3").allTextContents();
    await page.locator("[data-first]").getByRole("button", { name: "I know this" }).click();
    await expect(weeks.getByText(/^1 of \d+ readings done/)).toBeVisible();
    await page.reload();
    await expect(weeks.getByText(/^1 of \d+ readings done/)).toBeVisible();
    expect(await weeks.locator(".weeks__parts h3").allTextContents()).toEqual(parts);
    // A part that one does not want makes room for another.
    await weeks.locator(".weeks__parts > li").last().locator("summary").click();
    await weeks.getByRole("button", { name: "Something else in its place" }).click();
    await expect.poll(() => weeks.locator(".weeks__parts h3").allTextContents()).not.toContain(parts.at(-1));
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    expect(errors).toEqual([]);
  });

test("when the goal of the weeks is reached one is asked what has stayed, and may go on", async ({ page }) => {
  await page.goto("/next");
  await page.getByLabel("What to study from scratch").selectOption({ label: "Topology" });
  await page.getByRole("button", { name: "Begin from scratch" }).click();
  await expect(page.locator(".weeks")).toContainText("On the way to");
  // All of it is there, and something of it was read here.
  await page.evaluate(async () => {
    const s = JSON.parse(localStorage.getItem("arche-next")!);
    const at = Date.now();
    for (const p of s.stretch.parts) for (const id of p.read) s.says[id] = { has: true, at };
    localStorage.setItem("arche-next", JSON.stringify(s));
    const { readings } = (await (await fetch("/next/data")).json()) as { readings: { id: string; questions: { id: string }[] }[] };
    const drill = readings.find((r) => r.id === s.stretch.parts[0].read[0])!.questions[0].id;
    localStorage.setItem("arche-drills", JSON.stringify({ v: 1, piles: {}, met: {}, log: [{ drill, result: "right", given: 0, at }] }));
  });
  await page.reload();
  await expect(page.getByRole("heading", { name: "You have done what these weeks were for" })).toBeVisible();
  await expect(page.locator('.next__plan [data-kind="assess"]')).toContainText("What of it has stayed?");
  await page.getByRole("button", { name: "What comes now?" }).click();
  await expect(page.getByRole("heading", { name: "Your goal for the next weeks" })).toBeVisible();
  await expect(page.locator(".weeks").getByText(/^0 of \d+ readings done/)).toBeVisible();
});

test("a goal can be said in one's own words", async ({ page }) => {
  await page.goto("/next/path");
  await page.getByLabel("Or say in your own words").fill("determinant as volume");
  const found = page.locator(".aims__words .next__title");
  await expect(found.first()).toBeVisible();
  await found.first().click();
  await expect(page.locator('.path > [data-state="now"]')).toHaveCount(1);
});

test("what was answered some time ago comes back with another question, and not as a page to read again", async ({ page }) => {
  await before(page, ["placement/which-are-groups", "placement/what-always-holds"].map((drill) => ({ drill, days: 12, by: "next" })));
  const back = page.locator('.next__plan [data-kind="back"]');
  await expect(back.locator("li")).toHaveCount(2);
  await back.getByRole("button", { name: "Ask me" }).first().click();
  await back.getByRole("button", { name: "Show me" }).or(back.getByRole("button", { name: "Not sure" })).first().click();
  await expect(back.locator(".drill__after")).toBeVisible();
  const first = (await log(page)).at(-1)!;
  expect(["placement/which-are-groups", "placement/what-always-holds"]).not.toContain(first.drill);
  expect(first.by).toBe("next");
  // It was not there, so the same thing is asked in another way.
  await back.getByRole("button", { name: "Ask me again, in another way" }).click();
  await expect(back.locator(".drill__after")).toHaveCount(0);
  await back.getByRole("button", { name: "Show me" }).or(back.getByRole("button", { name: "Not sure" })).first().click();
  expect((await log(page)).at(-1)!.drill).not.toBe(first.drill);
  await expect(back.locator("[data-done]")).toHaveCount(1);
  // The other one is still where it was.
  await expect(back.locator("li")).toHaveCount(2);
});

test("an hour also holds something to write from memory, which is compared and then judged by oneself", async ({ page }) => {
  await before(page, ["fibres/equal-cosets", "fibres/uniform-fibres"].flatMap((r) => (placement[r] ?? []).map((q) => ({ drill: q.check ?? q.drill!, days: 5 }))), { from: 0.66 });
  await expect(page.locator('[data-kind="write"]')).toHaveCount(0);
  await page.getByRole("button", { name: "60 minutes" }).click();
  const write = page.locator('.next__plan [data-kind="write"]');
  await write.getByRole("button", { name: "Write it down" }).click();
  await expect(write).toContainText("Without looking");
  await expect(write.locator(".next__compare")).toHaveCount(0);
  await write.getByRole("button", { name: "Compare it with the page" }).click();
  await expect(write.locator(".next__compare").first()).toBeVisible();
  await write.getByRole("button", { name: "Something was missing" }).click();
  expect((await log(page)).at(-1)).toMatchObject({ result: "helped", drill: expect.stringMatching(/\/from-memory$/) });
});

for (const width of [1280, 390])
  test(`one may ask about a subject at any time, and see one thing at a time (${width})`, async ({ page }) => {
    await page.setViewportSize({ width, height: 900 });
    await tell(page, 1);
    await page.getByRole("button", { name: "Propose something without questions" }).click();
    await page.getByRole("button", { name: "Ask me about Topology" }).click();
    const n = await unsure(page);
    expect(n).toBeGreaterThanOrEqual(5);
    expect(n).toBeLessThanOrEqual(12);
    const topology = new Set(Object.values(parse(readFileSync(path.join(folder, "topology.yaml"), "utf8")).readings as typeof placement).flatMap((l) => l.map((q) => q.check ?? q.drill!)));
    expect((await log(page)).filter((l) => topology.has(l.drill)).length).toBeGreaterThan(0);
    await expect(page.locator("li", { hasText: /^Topology/ }).locator(".tag")).toHaveText("last asked today");
    await page.getByRole("button", { name: "One at a time" }).click();
    await expect(page.locator(".next__one")).toHaveCount(1);
    await expect(session(page)).toHaveCount(0);
    await page.reload();
    await expect(page.locator(".next__one")).toHaveCount(1);
    for (let i = 0; i < 12 && (await page.getByRole("button", { name: "Pass over this" }).isVisible()); i++) await page.getByRole("button", { name: "Pass over this" }).click();
    await expect(page.getByText("That was all for now.")).toBeVisible();
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
  });

test("what one wants to study now is proposed first", async ({ page }) => {
  await page.goto("/next");
  await page.getByRole("checkbox", { name: /Combinatorics/ }).check();
  await page.getByRole("button", { name: "Propose something without questions" }).click();
  await expect(page.locator("[data-first] .why")).toContainText("Combinatorics, about");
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
    await tell(page, 0);
    await page.getByRole("button", { name: "Propose something without questions" }).click();
    await expect(page.locator("[data-first] .next__title")).toBeVisible();
    // A beginner is not sent away from the beginning.
    await expect(page.locator(".next__step")).toHaveCount(0);
    await page.getByRole("button", { name: "Change what you said about yourself" }).click();
    await page.getByLabel("How far in Groups").selectOption("3");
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
/** What `/next` was told by somebody who has what the second proof needs, with everything below it, and not what the first one needs. */
async function told(page: Page, most = Infinity) {
  const { readings } = (await (await page.request.get("/next/known")).json()) as { readings: { id: string; needs: number[] }[] };
  const has = new Set<string>();
  const add = (r: { id: string; needs: number[] }) => {
    has.add(r.id);
    r.needs.forEach((i) => add(readings[i]));
  };
  for (const id of ["fibres/equal-cosets", "coset-actions/every-transitive-action", "fixed-points/congruence", "sylow/existence"]) add(readings.find((r) => r.id === id)!);
  const says = Object.fromEntries([["sylow/conjugacy", { has: false, at: 1 }], ...[...has].map((r) => [r, { has: true, at: 1 }])].slice(0, most));
  return JSON.stringify({ v: 1, from: 0.7, lacks: [], began: null, ended: null, says, later: {}, goal: null, set: {} });
}
async function signIn(page: Page, who: string) {
  await page.goto("/account");
  await page.getByLabel("Your email address").fill(`${who}@example.org`);
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("123456");
  await page.getByRole("button", { name: "Sign in" }).click();
  await expect(page.getByText(`You are signed in as ${who}@example.org`)).toBeVisible();
}
/** Keeps it where the page of somebody signed in looks for it. */
const keepFor = (page: Page, text: string) => page.evaluate((t) => localStorage.setItem(`arche-next.${JSON.parse(localStorage.getItem("arche-reader")!).id}`, t), text);

for (const width of [1280, 390])
  test(`somebody signed in, of whom enough is known, begins with the proof they can follow (${width})`, async ({ page }) => {
    await page.setViewportSize({ width, height: 900 });
    await signIn(page, `ready${width}`);
    await keepFor(page, await told(page));
    await page.goto("/atom/grp.sylow.containment");
    await expect(page.locator(".route__ready")).toHaveCount(1);
    expect(await proofs(page)).toEqual([fixedCoset, enlarge]);
    await expect(page.locator(".route").first().locator("> summary")).toContainText("You seem to have what it needs");
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(width);
    await page.locator(".route > summary b").last().click();
    await expect(page.locator(".route").last()).toHaveAttribute("open", "");
    // Sent to one proof, they find the list as it is.
    await page.goto("/desk");
    await page.goto(`/atom/grp.sylow.containment#${enlarge}`, { waitUntil: "networkidle" });
    expect(await proofs(page)).toEqual([enlarge, fixedCoset]);
  });

test("a visitor sees the proofs as they are listed, each with what one needs to follow it", async ({ page }) => {
  let asked = 0;
  page.on("request", (r) => void (r.url().endsWith("/next/known") && asked++));
  const text = await told(page);
  await page.addInitScript((t) => localStorage.setItem("arche-next", t), text);
  await page.goto("/atom/grp.sylow.containment", { waitUntil: "networkidle" });
  expect(await proofs(page)).toEqual([enlarge, fixedCoset]);
  await expect(page.locator(".route__ready")).toHaveCount(0);
  expect(asked).toBe(0);
  const needs = page.locator(".route__needs");
  await expect(needs).toHaveCount(2);
  await expect(needs.first()).toContainText("To follow it you need");
  // A tool opens beside the page, and the proof stays as it is.
  await needs.first().getByRole("link").first().click();
  await expect(page.locator("dialog.sheet .sheet__body")).not.toBeEmpty();
  await expect(page.locator(".route").first()).not.toHaveAttribute("open", "");
});

test("somebody signed in of whom little is known sees what a visitor sees", async ({ page }) => {
  await signIn(page, "little");
  await keepFor(page, await told(page, 4));
  await page.goto("/atom/grp.sylow.containment", { waitUntil: "networkidle" });
  expect(await proofs(page)).toEqual([enlarge, fixedCoset]);
  await expect(page.locator(".route__ready")).toHaveCount(0);
});

test("a reading goes into the reader's own calendar", async ({ page }) => {
  await before(page, [], { ended: Date.now(), began: Date.now() });
  const first = page.locator("[data-first]");
  await first.getByRole("button", { name: "Add to my calendar" }).click();
  await first.getByLabel("When?").fill("2027-01-04T18:30");
  const href = await first.locator(".next__title").getAttribute("href");
  const google = new URL((await first.getByRole("link", { name: "Google Calendar" }).getAttribute("href"))!);
  expect(google.searchParams.get("details")).toContain(href!);
  const file = page.waitForEvent("download");
  await first.getByRole("link", { name: "Calendar file" }).click();
  const text = readFileSync(await (await file).path(), "utf8");
  expect(text).toContain("BEGIN:VEVENT");
  expect(text).toContain(`DTSTART:${google.searchParams.get("dates")!.split("/")[0]}`);
  await first.getByLabel("When?").fill("");
  await expect(first.getByRole("link", { name: "Calendar file" })).toHaveCount(0);
});

test("an entry of the library can be the goal: the readings that lead there first, and then the entries themselves", async ({ page }) => {
  // Readings stand before it, and none shows it.
  const { id, end, readings } = await page.goto("/next").then(() =>
    page.evaluate(async () => {
      const { items } = (await (await fetch("/views/data/is-a-case-of")).json()) as { items: { id: string }[] };
      const { readings } = (await (await fetch("/next/data")).json()) as { readings: { id: string; title: string }[] };
      for (const { id } of items) {
        const end = (await (await fetch(`/next/to/${id}`)).json()) as { on: number[]; last: { id: string }[] };
        if (end.on.length && end.last.length) return { id, end, readings };
      }
      throw new Error("There is no such entry.");
    }),
  );
  expect((await page.request.get("/next/to/no.such.entry")).status()).toBe(404);
  const about = { far: {}, focus: ["groups"], began: 1, ended: 2, goal: `atom:${id}` };
  await before(page, [], about);
  await expect(page.locator("[data-first] .next__title")).toHaveAttribute("href", /^\/read\//);
  await before(page, [], { ...about, says: Object.fromEntries(readings.map((r) => [r.id, { has: true, at: Date.now() }])) });
  const step = page.locator('[data-kind="step"]').first();
  await expect(step.locator(".next__title")).toHaveAttribute("href", `/atom/${end.last[0].id}`);
  await step.getByRole("button", { name: "I know this" }).click();
  await expect(page.locator(`[data-kind="step"] a.next__title[href="/atom/${end.last[0].id}"]`)).toHaveCount(0);
});
