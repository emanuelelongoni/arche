import { expect, test, type CDPSession, type Page } from "@playwright/test";

const PAGE = "/atom/grp.cosets.lagrange";
const PROBLEM = "/atom/x.grp.cosets.index.04";
const place = (page: Page) => page.locator("#below-six details.answer");

/** Draws with a simulated pencil. The points are measured from the corner of the paper. */
async function draw(page: Page, cdp: CDPSession, points: [number, number][], buttons = 1) {
  await page.locator(".pad svg").first().scrollIntoViewIfNeeded();
  const b = (await page.locator(".pad svg").first().boundingBox())!;
  const at = (type: string, [x, y]: [number, number], on: number) => cdp.send("Input.dispatchMouseEvent", { type: type as "mouseMoved", x: b.x + x, y: b.y + y, button: "left", buttons: on, pointerType: "pen", force: 0.5, clickCount: 1 });
  await at("mousePressed", points[0], buttons);
  for (const [i, p] of points.slice(1).entries()) for (let k = 1; k <= 5; k++) await at("mouseMoved", [points[i][0] + ((p[0] - points[i][0]) * k) / 5, points[i][1] + ((p[1] - points[i][1]) * k) / 5], buttons);
  await at("mouseReleased", points.at(-1)!, 0);
}
const letter = (x: number, y: number): [number, number][] => [[x, y - 12], [x + 12, y], [x, y + 12]];
const ink = (page: Page) => page.locator(".pad svg path:not(.pad__rule):not(:last-child)");
const act = (page: Page, name: string) => page.locator(".pad__acts").getByRole("button", { name, exact: true }).click();

test.beforeEach(({ page }) => {
  page.on("pageerror", (e) => {
    throw e;
  });
});

test("paper: write, erase, undo, redo, make room, clear, and next time it opens as paper", async ({ page }) => {
  await page.goto(PROBLEM);
  await page.getByText("Write your solution").click();
  await page.getByRole("button", { name: "By hand" }).click();
  const cdp = await page.context().newCDPSession(page);
  for (const y of [40, 100]) for (const x of [40, 80]) await draw(page, cdp, letter(x, y));
  await expect(ink(page)).toHaveCount(4);
  await act(page, "Eraser");
  await draw(page, cdp, [[30, 100], [130, 100]]);
  await expect(ink(page)).toHaveCount(2);
  await act(page, "Undo");
  await expect(ink(page)).toHaveCount(4);
  await act(page, "Redo");
  await expect(ink(page)).toHaveCount(2);
  await act(page, "Undo");
  const lowest = () => page.locator(".pad svg").evaluate((s) => Math.max(...[...s.querySelectorAll<SVGPathElement>("path:not(.pad__rule)")].map((p) => { const b = p.getBBox(); return b.y + b.height; })));
  const before = await lowest();
  await act(page, "Make room");
  await draw(page, cdp, [[300, 70], [300, 70]]);
  await expect.poll(lowest).toBeGreaterThan(before + 80);
  // The pencil is in the hand again.
  await draw(page, cdp, letter(40, 100));
  await expect(ink(page)).toHaveCount(5);
  await act(page, "Clear");
  await expect(ink(page)).toHaveCount(0);
  await act(page, "Undo");
  await expect(ink(page)).toHaveCount(5);
  await page.waitForTimeout(600);
  await page.goto("/atom/x.grp.cosets.cosets.04");
  await page.getByText("Write your solution").click();
  await expect(page.locator(".pad")).toBeVisible();
});

test("a finger writes, until there is a pencil; then it scrolls", async ({ page }) => {
  await page.goto(PROBLEM);
  await page.getByText("Write your solution").click();
  await page.getByRole("button", { name: "By hand" }).click();
  const cdp = await page.context().newCDPSession(page);
  const swipe = async () => {
    const b = (await page.locator(".pad svg").boundingBox())!;
    for (let i = 0; i <= 10; i++) await cdp.send("Input.dispatchTouchEvent", { type: i ? "touchMove" : "touchStart", touchPoints: [{ x: b.x + 100, y: b.y + 260 - i * 20 }] });
    await cdp.send("Input.dispatchTouchEvent", { type: "touchEnd", touchPoints: [] });
  };
  await page.locator(".pad svg").scrollIntoViewIfNeeded();
  const top = () => page.evaluate(() => scrollY);
  const at = await top();
  await swipe();
  await expect(ink(page)).toHaveCount(1);
  expect(await top()).toBe(at);
  await draw(page, cdp, letter(40, 40));
  await expect(ink(page)).toHaveCount(2);
  await page.evaluate(() => scrollTo(0, 0));
  await page.locator(".pad svg").scrollIntoViewIfNeeded();
  await page.waitForTimeout(600);
  const from = await top();
  await swipe();
  await expect.poll(top).not.toBe(from);
  await expect(ink(page)).toHaveCount(2);
});

test("handwriting is read, put right, confirmed and reviewed, and a remark shows the ink", async ({ page }) => {
  await page.goto("/account");
  await page.getByLabel("Your email address").fill("writer@example.org");
  await page.getByRole("button", { name: "Send me a code" }).click();
  await page.getByLabel(/The code we sent/).fill("123456");
  await page.getByRole("button", { name: "Sign in" }).click();
  await expect(page.getByText("You are signed in as writer@example.org")).toBeVisible();
  const post = (body: object) => page.evaluate(async (b) => (await fetch("/api/handwriting", { method: "POST", body: JSON.stringify(b) })).status, body);
  expect(await post({ pictures: ["PHN2Zz4="], rows: 1 })).toBe(400);
  expect(await post({ pictures: [], rows: 1 })).toBe(400);
  expect(await post({ pictures: Array(7).fill("x"), rows: 1 })).toBe(413);

  await page.goto(PAGE);
  await place(page).locator("summary").first().click();
  await place(page).getByRole("button", { name: "By hand" }).click();
  await expect(place(page).getByText("a picture of it is sent there too")).toBeVisible();
  const cdp = await page.context().newCDPSession(page);
  for (const y of [40, 100]) for (const x of [40, 80]) await draw(page, cdp, letter(x, y));
  const button = (name: string) => place(page).getByRole("button", { name, exact: true });
  await button("Ask for a review").click();
  await expect(place(page).getByRole("status")).toContainText("First have your handwriting read");
  await button("Read my handwriting").click();
  const lines = place(page).locator(".inkread__lines li");
  await expect(lines).toHaveCount(2);
  await expect(lines.nth(0).locator("svg.handview > path")).toHaveCount(2);
  // Not confirmed yet, so nothing can be reviewed.
  await button("Ask for a review").click();
  await expect(place(page).getByRole("status")).toContainText("First have your handwriting read");
  await expect(lines.nth(1)).toContainText("Not sure of this line.");
  await lines.nth(1).locator(".inkread__other").click();
  await expect(lines.nth(1)).not.toContainText("Not sure");
  await lines.nth(1).locator(".inkread__text").click();
  await lines.nth(1).locator(".cm-content").fill("so it is commutative");
  await button("This is what I wrote").click();
  await button("Ask for a review").click();
  const review = place(page).getByLabel("Review", { exact: true });
  await expect(review).toContainText("Something seems to be wrong.");
  await expect(review.locator(".mark--error svg.handview > path")).toHaveCount(2);
  await expect(review.locator(".paper svg.handview")).toHaveCount(2);;
  await expect(review).not.toContainText("changed your answer since");

  // A new line: the review is of what stood there, and what was put right by hand is not read anew.
  await draw(page, cdp, letter(40, 160));
  await expect(review).toContainText("You have changed your answer since.");
  await button("Read my handwriting").click();
  await expect(lines).toHaveCount(3);
  await expect(lines.nth(1)).toContainText("so it is commutative");
  await button("This is what I wrote").click();
  await page.waitForTimeout(600);
  await page.reload();
  await place(page).locator("summary").first().click();
  await place(page).getByText("Your handwriting in words").click();
  await expect(lines).toHaveCount(3);
});
