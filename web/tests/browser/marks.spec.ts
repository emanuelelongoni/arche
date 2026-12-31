import { expect, test, type Locator, type Page } from "@playwright/test";
import { device, look, settled, signIn } from "./account";

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";
const passage = (page: Page, n = 0) => page.locator("main article p, main p").filter({ hasText: /.{140}/ }).nth(n);
const marks = (page: Page) => page.locator(".layer__marks path[d]:not([d=''])");
const drawn = (page: Page) => page.locator(".layer__ink g path");
const signs = (page: Page) => page.locator(".remark__sign:not([data-bare])");
const tool = async (page: Page, name: RegExp) => {
  await expect(page.locator(".case")).toBeVisible();
  const shut = page.getByRole("button", { name: "Write on this page" });
  if (await shut.isVisible()) await shut.click();
  await page.getByRole("button", { name }).click();
  await expect(page.locator(".layer__marks")).toBeAttached();
};
const COMMENT = /^Comment, on words/;
const LOOSEN = /^Let go of the words/;
/** From the beginning of a passage, over its words. */
async function over(page: Page, on: Locator, dx = 240, dy = 0) {
  await on.scrollIntoViewIfNeeded();
  const b = (await on.boundingBox())!;
  await page.mouse.move(b.x + 20, b.y + 14);
  await page.mouse.down();
  await page.mouse.move(b.x + 20 + dx / 2, b.y + 14 + dy / 2, { steps: 4 });
  await page.mouse.move(b.x + 20 + dx, b.y + 14 + dy, { steps: 4 });
  await page.mouse.up();
}
const press = async (page: Page, on: Locator) => {
  const b = (await on.boundingBox())!;
  await page.mouse.click(b.x + 60, b.y + 14);
};

test.beforeEach(({ page }) => {
  page.on("pageerror", (e) => {
    throw e;
  });
});

test("the highlighter takes the words, keeps to them when the page narrows, and lets go of them", async ({ page }) => {
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  await over(page, passage(page), 300, 31);
  await expect(marks(page)).toHaveCount(1);
  await expect(drawn(page)).toHaveCount(0);
  await page.reload();
  await expect(marks(page)).toHaveCount(1);
  // The words are the same on a narrow page, on more lines.
  const lines = async () => (await marks(page).getAttribute("d"))!.split("M").length - 1;
  const wide = await lines();
  // A note in the margin stands in the middle of these words, and is not marked with them.
  expect(wide).toBe(2);
  await page.setViewportSize({ width: 390, height: 844 });
  await expect.poll(lines).toBeGreaterThan(wide);
  await page.setViewportSize({ width: 1024, height: 1366 });
  await expect.poll(lines).toBe(wide);
  // With the case shut a press on them opens the mark.
  await press(page, passage(page));
  await page.getByRole("button", { name: LOOSEN }).click();
  await expect(marks(page)).toHaveCount(0);
  await expect(drawn(page)).toHaveCount(wide);
});

test("what was just drawn comes back as it was drawn, and undo ties it to the words again", async ({ page }) => {
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  await over(page, passage(page), 300, 62);
  await page.getByRole("button", { name: LOOSEN }).click();
  await expect(drawn(page)).toHaveCount(1);
  await expect(marks(page)).toHaveCount(0);
  await page.getByRole("button", { name: "Undo" }).click();
  await expect(drawn(page)).toHaveCount(0);
  await expect(marks(page)).toHaveCount(1);
  await tool(page, /^Eraser/);
  await press(page, passage(page));
  await expect(marks(page)).toHaveCount(0);
  await page.getByRole("button", { name: "Undo" }).click();
  await expect(marks(page)).toHaveCount(1);
});

test("a comment on words: written with a formula, read, changed, found on the desk", async ({ page }) => {
  await page.goto(READING);
  await tool(page, COMMENT);
  await over(page, passage(page, 1), 240, 31);
  const box = page.getByRole("dialog", { name: "Your comment" });
  await expect(box).toContainText("Private: no reader or editor sees this.");
  await box.locator(".cm-content").pressSequentially("Why is $H$ not enough?");
  // A press elsewhere closes it and does nothing else.
  await page.mouse.click(1000, 300);
  await expect(box).toHaveCount(0);
  await expect(signs(page)).toHaveCount(1);
  await expect(page.locator(".remark")).toHaveCount(1);
  await page.getByRole("button", { name: "Done writing" }).click();
  await page.reload();
  await signs(page).click();
  await expect(box.locator(".katex")).toHaveCount(1);
  await box.getByRole("button", { name: "Change this comment" }).click();
  await box.locator(".cm-content").press("End");
  await box.locator(".cm-content").pressSequentially(" Now clear.");
  await page.keyboard.press("Escape");
  await expect(box).toHaveCount(0);
  await page.goto("/desk");
  await expect(page.locator(".remarks li")).toHaveCount(1);
  await expect(page.locator(".remarks li")).toContainText("Now clear.");
  await expect(page.locator(".remarks blockquote .katex").first()).toBeVisible();
});

test("a comment on no words stands where it was put, and one left empty was not meant", async ({ page }) => {
  await page.goto(READING);
  await tool(page, COMMENT);
  await page.mouse.click(1000, 300);
  const box = page.getByRole("dialog", { name: "Your comment" });
  await expect(box.locator(".cm-content")).toBeFocused();
  // Nothing is kept before something is in it: not over a reload, and not as a step to undo.
  await page.reload();
  await expect(page.locator(".case")).toBeVisible();
  await tool(page, COMMENT);
  await expect(page.locator(".remark")).toHaveCount(0);
  await page.mouse.click(1000, 300);
  await expect(box.locator(".cm-content")).toBeFocused();
  await page.keyboard.press("Escape");
  await expect(page.locator(".remark")).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Undo" })).toBeDisabled();
  await page.mouse.click(1000, 300);
  await box.locator(".cm-content").pressSequentially("Read this again");
  await page.keyboard.press("Escape");
  await expect(signs(page)).toHaveCount(1);
  const at = (await signs(page).boundingBox())!;
  expect(Math.abs(at.y + at.height / 2 - 300)).toBeLessThan(6);
  await page.reload();
  await expect(signs(page)).toHaveCount(1);
  expect(Math.abs((await signs(page).boundingBox())!.y - at.y)).toBeLessThan(6);
});

test("to undo an older step does not take the words of a comment with it", async ({ page }) => {
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  await over(page, passage(page));
  await over(page, passage(page, 1));
  await page.getByRole("button", { name: /^Your highlight/ }).first().press("Enter");
  await page.getByRole("button", { name: /^Add a comment/ }).click();
  const field = page.getByRole("dialog", { name: "Your comment" }).locator(".cm-content");
  await field.pressSequentially("Kept");
  await page.keyboard.press("Escape");
  await page.getByRole("button", { name: "Undo" }).click();
  await expect(signs(page)).toHaveCount(0);
  await expect(marks(page)).toHaveCount(2);
  await page.getByRole("button", { name: "Undo" }).click();
  await expect(marks(page)).toHaveCount(1);
});

test("words selected before the case is opened are what the highlighter takes", async ({ page }) => {
  await page.goto(READING);
  await expect(page.locator(".case")).toBeVisible();
  const quote = await passage(page).evaluate((p) => {
    const r = document.createRange();
    const t = [...p.childNodes].find((n): n is Text => n instanceof Text && n.length > 40)!;
    r.setStart(t, 0);
    r.setEnd(t, 24);
    getSelection()!.removeAllRanges();
    getSelection()!.addRange(r);
    return t.data.slice(0, 24).trim();
  });
  for (const name of ["Write on this page", "Highlighter"]) {
    await page.getByRole("button", { name }).focus();
    await page.keyboard.press("Enter");
  }
  await expect(page.getByRole("button", { name: `Your highlight: ${quote}` })).toBeAttached();
});

test("on a phone a finger marks words, and the comment stays within the window", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto(READING);
  await tool(page, COMMENT);
  const b = (await passage(page).boundingBox())!;
  const cdp = await page.context().newCDPSession(page);
  for (let i = 0; i <= 10; i++) await cdp.send("Input.dispatchTouchEvent", { type: i ? "touchMove" : "touchStart", touchPoints: [{ x: b.x + 20 + i * 18, y: b.y + 14 }] });
  await cdp.send("Input.dispatchTouchEvent", { type: "touchEnd", touchPoints: [] });
  const box = page.getByRole("dialog", { name: "Your comment" });
  await expect(box.locator(".cm-content")).toBeVisible();
  await expect(marks(page)).toHaveCount(1);
  const at = (await box.boundingBox())!;
  expect(at.x).toBeGreaterThanOrEqual(0);
  expect(at.x + at.width).toBeLessThanOrEqual(390);
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
});

test("marks are on the reader's other devices, and nobody else gets them", async ({ browser }) => {
  const [pad, mac, other] = [await device(browser), await device(browser), await device(browser)];
  await signIn(pad, "marks-one");
  await signIn(mac, "marks-one");
  await signIn(other, "marks-two");
  await pad.goto(READING);
  await tool(pad, COMMENT);
  await over(pad, passage(pad));
  await pad.getByRole("dialog", { name: "Your comment" }).locator(".cm-content").pressSequentially("Mine alone");
  await pad.keyboard.press("Escape");
  await settled(pad);
  await mac.goto(READING);
  await expect(async () => {
    await look(mac);
    await expect(signs(mac)).toHaveCount(1, { timeout: 500 });
  }).toPass();
  await settled(other);
  await other.goto(READING);
  await expect(other.locator(".case")).toBeVisible();
  await other.waitForTimeout(500);
  await expect(other.locator(".remark")).toHaveCount(0);
});

test("to let go of the words of a comment just written leaves the comment alone", async ({ page }) => {
  await page.goto(READING);
  await tool(page, COMMENT);
  await over(page, passage(page), 200);
  await page.getByRole("dialog", { name: "Your comment" }).locator(".cm-content").pressSequentially("Hello");
  await page.getByRole("button", { name: LOOSEN }).click();
  await expect(marks(page)).toHaveCount(0);
  await expect(page.locator(".remark")).toHaveCount(1);
  await expect(drawn(page)).toHaveCount(1);
});

/** Changes the first mark as it is stored. */
const rewrite = (page: Page, how: "way" | "words" | "empty") =>
  page.evaluate(async (how) => {
    const done = <T>(r: IDBRequest<T>) => new Promise<T>((yes, no) => ((r.onsuccess = () => yes(r.result)), (r.onerror = no)));
    const db = await done(indexedDB.open("arche-study", 1));
    const papers = db.transaction("papers", "readwrite").objectStore("papers");
    const p = (await done(papers.getAll())).find((x) => x.id.startsWith("page:"));
    const a = p.things[0].anchor;
    if (how === "empty") a.quote = "";
    else if (a.way.startsWith("#part-")) a.way = "#part-1";
    else if (how === "way") a.way = a.way.replace(/nth-of-type\((\d+)\)(?!.*nth-of-type)/, (_: string, n: string) => `nth-of-type(${+n + 1})`);
    else Object.assign(a, { quote: "the", before: "words that were taken out, ", after: " like all that followed" });
    await done(papers.put(p));
    db.close();
  }, how);

test("the eraser passes over a comment, and takes it only when it is put down on it", async ({ page }) => {
  await page.goto(READING);
  await tool(page, COMMENT);
  await over(page, passage(page));
  await page.getByRole("dialog", { name: "Your comment" }).locator(".cm-content").pressSequentially("Precious");
  await page.keyboard.press("Escape");
  await tool(page, /^Eraser/);
  await over(page, passage(page), 200);
  await expect(signs(page)).toHaveCount(1);
  await press(page, passage(page));
  await expect(signs(page)).toHaveCount(0);
  await page.getByRole("button", { name: "Put it back" }).click();
  await expect(signs(page)).toHaveCount(1);
});

test("a mark follows its words, is on no others, and can be removed on the desk", async ({ page }) => {
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  await over(page, passage(page), 200);
  const place = await marks(page).getAttribute("d");
  await page.waitForTimeout(400);
  await rewrite(page, "way");
  await page.reload();
  await expect(marks(page)).toHaveAttribute("d", place!);
  await rewrite(page, "words");
  await page.reload();
  await expect(page.locator(".case")).toBeVisible();
  await expect(page.locator(".layer__marks")).toBeAttached();
  await page.waitForTimeout(400);
  await expect(marks(page)).toHaveCount(0);
  // One with no words, as from a damaged copy, does not keep the page searching for ever.
  await rewrite(page, "empty");
  await page.reload();
  await expect(page.locator(".layer__marks")).toBeAttached();
  await page.waitForTimeout(400);
  await expect(marks(page)).toHaveCount(0);
  await page.goto("/desk");
  await page.getByRole("button", { name: /^Remove the highlight/ }).click();
  await page.getByRole("button", { name: "Remove for good" }).click();
  await expect(page.locator(".remarks")).toHaveCount(0);
  await expect(page.getByRole("heading", { name: "Pages you have written on" })).toHaveCount(0);
});

test("with the case shut a tap of the pencil is a click, after the highlighter too, and another ink is another colour", async ({ page }) => {
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  await over(page, passage(page), 200);
  const ink = () => marks(page).evaluate((e) => (e as SVGElement).style.fill);
  const was = await ink();
  await page.locator(".case").getByRole("button", { name: "Red ink" }).click();
  await over(page, passage(page), 200);
  await expect(marks(page)).toHaveCount(1);
  expect(await ink()).not.toBe(was);
  await page.getByRole("button", { name: "Done writing" }).click();
  // An iPad's browser makes no click of its own here, since the touch was refused.
  const b = (await passage(page).boundingBox())!;
  await page.evaluate(({ x, y }) => {
    const on = document.elementFromPoint(x, y)!;
    on.dispatchEvent(Object.assign(new Event("touchstart", { bubbles: true, cancelable: true }), { changedTouches: [{ touchType: "stylus" }] }));
    for (const type of ["pointerdown", "pointerup"]) on.dispatchEvent(new PointerEvent(type, { bubbles: true, cancelable: true, pointerId: 9, pointerType: "pen", clientX: x, clientY: y }));
  }, { x: b.x + 60, y: b.y + 14 });
  await expect(page.getByRole("button", { name: LOOSEN })).toBeVisible();
});

test("a heading stays a heading, and is not looked for in the contents", async ({ page }) => {
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  const heading = page.locator("main h2#part-2, main #part-2 h2").first();
  await over(page, heading, (await heading.boundingBox())!.width - 24);
  await expect(marks(page)).toHaveCount(1);
  const place = await marks(page).getAttribute("d");
  await page.waitForTimeout(400);
  await rewrite(page, "way");
  await page.reload();
  await expect(marks(page)).toHaveAttribute("d", place!);
});

const [wide, narrow] = [{ width: 1500, height: 900 }, { width: 390, height: 844 }];
for (const [first, then, from] of [[wide, narrow, "wide"], [narrow, wide, "narrow"]] as const) test(`words marked in a margin note on a ${from} page are marked where the note is shown at any width`, async ({ page }) => {
  const sign = page.getByRole("button", { name: /^Your highlight/ });
  /** The mark lies on the note that is shown. */
  const onNote = (n: number) =>
    expect
      .poll(async () => {
        const [b, on] = [await marks(page).first().boundingBox(), await page.locator(".aside:visible").nth(n).boundingBox()];
        return !!b && !!on && b.x >= on.x - 4 && b.x + b.width <= on.x + on.width + 4 && b.y >= on.y - 4 && b.y + b.height <= on.y + on.height + 8;
      })
      .toBe(true);
  await page.setViewportSize(first);
  await page.goto(READING);
  await tool(page, /^Highlighter/);
  const note = page.locator(".aside:visible").first();
  // Away from the pencil case, which covers the foot of a narrow page.
  await note.evaluate((e) => e.scrollIntoView({ block: "center", behavior: "instant" }));
  await over(page, note.locator(".aside__p").first(), 70, 0);
  await expect(sign).toHaveCount(1);
  await onNote(0);
  await page.setViewportSize(then);
  await onNote(0);
  await page.reload();
  await onNote(0);
  await page.setViewportSize(first);
  await tool(page, /^Eraser/);
  await onNote(0);
  await note.evaluate((e) => e.scrollIntoView({ block: "center", behavior: "instant" }));
  const b = (await marks(page).first().boundingBox())!;
  await page.mouse.click(b.x + b.width / 2, b.y + b.height / 2);
  await expect(sign).toHaveCount(0);
});
