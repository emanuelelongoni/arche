import { expect, test } from "@playwright/test";
import { visitRecorded } from "./reading";
import { signIn } from "./account";

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";

test("a mistake is reported without an account, with the passage selected, and read by those who look after the site", async ({ page, browser }) => {
  await page.goto(READING);
  await page.locator("main p").first().selectText();
  const passage = (await page.evaluate(() => getSelection()!.toString())).replace(/\s+/g, " ").trim().slice(0, 30);
  await page.getByRole("button", { name: "Report a mistake" }).click();
  await expect(page.locator(".mistake q")).toContainText(passage);
  await page.getByLabel("What is wrong?").fill('This is false for <b>n = 1</b> <img src=x onerror="window.broken=1">');
  await page.getByRole("button", { name: "Send", exact: true }).click();
  await expect(page.getByText("Thank you. It has arrived")).toBeVisible();

  const mine = await (await browser.newContext()).newPage();
  await signIn(mine, "stranger");
  await mine.goto("/reports");
  await expect(mine.getByText("Only those who look after the site")).toBeVisible();
  await mine.goto("/account");
  await mine.getByRole("button", { name: "Sign out" }).click();
  await expect(mine.getByLabel("Your email address")).toBeVisible();
  await signIn(mine, "invited");
  await mine.goto("/reports");
  const report = mine.locator(".report", { hasText: "This is false for <b>n = 1</b>" });
  await expect(report).toContainText(passage);
  expect(await mine.evaluate(() => "broken" in window)).toBe(false);
  await report.getByRole("button", { name: "Dealt with" }).click();
  await expect(report).toHaveCount(0);
  await mine.reload();
  await expect(mine.getByRole("heading", { name: "Reported mistakes" })).toBeVisible();
  await expect(report).toHaveCount(0);
});

test("a flood is stopped, and what is not a report is refused", async ({ request }) => {
  const send = (data: object, from = "192.0.2.7") => request.post("/api/report", { data, headers: { "x-forwarded-for": from } }).then((r) => r.status());
  expect(await send({ page: "//elsewhere.example", said: "x" })).toBe(400);
  expect(await send({ page: "/", said: "  " })).toBe(400);
  expect(await send({ page: "/", said: "x".repeat(4001) })).toBe(413);
  for (let i = 0; i < 20; i++) expect(await send({ page: "/", said: "x" })).toBe(200);
  expect(await send({ page: "/", said: "x" })).toBe(429);
  expect(await send({ page: "/", said: "x" }, "192.0.2.8")).toBe(200);
  expect((await request.get("/api/report")).status()).toBe(403);
});

test("a passage selected before the scripts arrive can still be reported", async ({ page }) => {
  let resume!: () => void;
  const scripts = new Promise<void>((resolve) => (resume = resolve));
  await page.route("**/_next/static/**/*.js*", async (route) => {
    await scripts;
    await route.continue();
  });
  let quote: string;
  try {
    await page.goto(READING, { waitUntil: "commit" });
    quote = await page.locator("main p").first().evaluate((paragraph) => new Promise<string>((resolve) => {
      const selection = getSelection()!;
      document.addEventListener("selectionchange", () => resolve(selection.toString().replace(/\s+/g, " ").trim().slice(0, 30)), { once: true });
      selection.selectAllChildren(paragraph);
    }));
  } finally {
    resume();
  }
  expect(quote).not.toBe("");
  await visitRecorded(page);
  await page.getByRole("button", { name: "Report a mistake" }).click();
  await expect(page.locator(".mistake q")).toContainText(quote);
});
