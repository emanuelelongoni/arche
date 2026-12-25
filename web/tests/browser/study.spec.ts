import { readFile } from "node:fs/promises";
import { expect, test, type CDPSession, type Page } from "@playwright/test";

const READING = "/read/dev.grp.cosets.lagrange.equal-cosets";
const STATEMENT = "/atom/grp.sylow.existence";
interface Rec {
  id: string;
  title: string;
  strokes: { id: string; pts: number[][] }[];
  things: { type: string; source?: string }[];
  answer?: { source: string; hand: { strokes: unknown[] } | null };
  ask?: unknown;
}

const papers = (page: Page) =>
  page.evaluate(
    () =>
      new Promise<unknown>((yes, no) => {
        const r = indexedDB.open("arche-study", 1);
        r.onupgradeneeded = () => r.result.createObjectStore("papers", { keyPath: "id" });
        r.onerror = () => no(r.error);
        r.onsuccess = () => {
          const g = r.result.transaction("papers").objectStore("papers").getAll();
          g.onsuccess = () => (r.result.close(), yes(g.result));
        };
      }),
  ) as Promise<Rec[]>;
const strokesOf = async (page: Page, id: string) => (await papers(page)).find((p) => p.id === id)?.strokes.length ?? 0;
const kept = (page: Page, id: string, n: number) => expect.poll(() => strokesOf(page, id)).toBe(n);

type Kind = "pen" | "mouse";
async function line(cdp: CDPSession, x: number, y: number, kind: Kind = "pen", dx = 150, dy = 0) {
  const at = (type: string, i: number) => cdp.send("Input.dispatchMouseEvent", { type: type as "mouseMoved", x: x + (dx * i) / 12, y: y + (dy * i) / 12, button: "left", buttons: type === "mouseReleased" ? 0 : 1, pointerType: kind, force: 0.5, clickCount: 1 });
  await at("mousePressed", 0);
  for (let i = 1; i <= 12; i++) await at("mouseMoved", i);
  await at("mouseReleased", 12);
}
async function fingers(cdp: CDPSession, path: { x: number; y: number }[][]) {
  for (const [i, touchPoints] of path.entries()) await cdp.send("Input.dispatchTouchEvent", { type: i ? "touchMove" : "touchStart", touchPoints: touchPoints.map((p, id) => ({ ...p, id })) });
  await cdp.send("Input.dispatchTouchEvent", { type: "touchEnd", touchPoints: [] });
}
/** Opens a page and waits until one can write on it. */
async function open(page: Page, url: string) {
  await page.goto(url);
  await expect(page.locator(".case")).toBeVisible();
  await expect(page.locator(".layer__ink")).toBeAttached();
  return page.context().newCDPSession(page);
}
const board = async (page: Page) => {
  await page.goto("/desk");
  await page.getByRole("button", { name: "New whiteboard" }).click();
  await page.waitForURL("**/board/*");
  await expect(page.locator(".layer__ink")).toBeAttached();
  return { id: `board:${page.url().split("/").at(-1)}`, cdp: await page.context().newCDPSession(page) };
};
const drawn = (page: Page) => page.locator(".layer__ink g path");

test.beforeEach(({ page }) => {
  page.on("pageerror", (e) => {
    throw e;
  });
});

for (const url of [READING, STATEMENT])
  test(`a pencil writes at once on ${url}, and the writing is there after a reload`, async ({ page }) => {
    const cdp = await open(page, url);
    await line(cdp, 300, 500);
    await expect(drawn(page)).toHaveCount(1);
    await kept(page, `page:${url}`, 1);
    await page.reload();
    await expect(drawn(page)).toHaveCount(1);
    await expect(drawn(page)).toBeVisible();
  });

test("writing is kept when the page is left at once", async ({ page }) => {
  const cdp = await open(page, READING);
  await line(cdp, 300, 500);
  await page.reload();
  await expect(drawn(page)).toHaveCount(1);
});

test("a finger scrolls and does not write, also after a pencil", async ({ page }) => {
  const cdp = await open(page, READING);
  const swipe = () => fingers(cdp, Array.from({ length: 12 }, (_, i) => [{ x: 500, y: 900 - i * 40 }]));
  await swipe();
  await expect.poll(() => page.evaluate(() => scrollY)).toBeGreaterThan(150);
  await expect(drawn(page)).toHaveCount(0);
  await line(cdp, 300, 500);
  await expect(drawn(page)).toHaveCount(1);
  await page.waitForTimeout(600); // a touch just after the pencil passes for a palm
  const before = await page.evaluate(() => scrollY);
  await swipe();
  await expect.poll(() => page.evaluate(() => scrollY)).toBeGreaterThan(before + 150);
  await expect(drawn(page)).toHaveCount(1);
});

test("a mouse writes only when the pencil case is open", async ({ page }) => {
  const cdp = await open(page, READING);
  await line(cdp, 300, 500, "mouse");
  await expect(drawn(page)).toHaveCount(0);
  await page.getByRole("button", { name: "Write on this page" }).click();
  await line(cdp, 300, 500, "mouse");
  await expect(drawn(page)).toHaveCount(1);
});

test("erase, undo, redo, clear and put back", async ({ page }) => {
  const cdp = await open(page, READING);
  await page.getByRole("button", { name: "Write on this page" }).click();
  await line(cdp, 300, 500);
  await line(cdp, 300, 600);
  await expect(drawn(page)).toHaveCount(2);
  await page.getByRole("button", { name: "Eraser" }).click();
  await line(cdp, 370, 480, "pen", 0, 40);
  await expect(drawn(page)).toHaveCount(1);
  await page.getByRole("button", { name: "Undo" }).click();
  await expect(drawn(page)).toHaveCount(2);
  await page.getByRole("button", { name: "Redo" }).click();
  await expect(drawn(page)).toHaveCount(1);
  await page.getByRole("button", { name: "Clear this page" }).click();
  await expect(drawn(page)).toHaveCount(0);
  await page.getByRole("button", { name: "Put it back" }).click();
  await expect(drawn(page)).toHaveCount(1);
  await kept(page, `page:${READING}`, 1);
});

test("a whiteboard: write, zoom with two fingers, move with one, find it on the desk", async ({ page }) => {
  const { id, cdp } = await board(page);
  await line(cdp, 300, 500);
  await expect(drawn(page)).toHaveCount(1);
  const place = async () => {
    const m = (await page.locator(".layer__ink g").getAttribute("transform"))!.match(/-?[\d.]+/g)!.map(Number);
    return { x: m[0], y: m[1], k: m[2] };
  };
  const first = await place();
  await page.waitForTimeout(600);
  await fingers(cdp, Array.from({ length: 10 }, (_, i) => [{ x: 480 - i * 15, y: 700 }, { x: 560 + i * 15, y: 700 }]));
  const near = await place();
  expect(near.k).toBeGreaterThan(first.k * 1.5);
  await fingers(cdp, Array.from({ length: 10 }, (_, i) => [{ x: 500 + i * 10, y: 700 }]));
  const moved = await place();
  expect(moved.k).toBe(near.k);
  expect(moved.x).toBeGreaterThan(near.x + 50);
  await expect(drawn(page)).toHaveCount(1);
  await page.getByLabel("The name of this whiteboard").fill("Cosets by hand");
  await kept(page, id, 1);
  await page.getByRole("link", { name: "To your desk" }).click();
  await expect(page.getByRole("link", { name: "Cosets by hand" })).toBeVisible();
});

test("a typed note is set as mathematics and kept", async ({ page }) => {
  const { cdp } = await board(page);
  await page.getByRole("button", { name: "Type a note" }).click();
  await cdp.send("Input.dispatchMouseEvent", { type: "mousePressed", x: 300, y: 500, button: "left", buttons: 1, clickCount: 1 });
  await cdp.send("Input.dispatchMouseEvent", { type: "mouseReleased", x: 300, y: 500, button: "left", clickCount: 1 });
  await expect(page.locator(".typed .cm-focused")).toBeVisible();
  await page.keyboard.type("Here $x \\in G$");
  await page.locator(".board__stage").click({ position: { x: 700, y: 900 } });
  await expect(page.locator(".card__text .katex")).toBeVisible();
  await expect.poll(async () => (await papers(page)).flatMap((p) => p.things).map((t) => t.source)).toEqual(["Here $x \\in G$"]);
  await page.reload();
  await expect(page.locator(".card__text .katex")).toBeVisible();
});

const PROBLEM = "x.grp.cosets.index.04";
test("an answer: typed with formulas set in place, by keyboard and by hand, and all of it kept", async ({ page }) => {
  await page.goto(`/atom/${PROBLEM}`);
  await page.getByText("Write your solution").click();
  await page.locator(".typed .cm-content").click();
  await page.keyboard.type("If $h^{-1}k \\in H$ then ");
  const formulas = page.locator(".typed .katex");
  await expect(formulas).toHaveCount(1);
  // The caret goes back into the formula: it opens, and closes again.
  for (let i = 0; i < 9; i++) await page.keyboard.press("ArrowLeft");
  await expect(formulas).toHaveCount(0);
  await page.keyboard.press("Control+End");
  await expect(formulas).toHaveCount(1);
  await page.keyboard.type("k \\in H, and ");
  await expect(formulas).toHaveCount(2);
  await page.getByRole("group", { name: "Symbols" }).getByRole("button", { name: "More" }).click();
  await page.getByRole("button", { name: "Fraction" }).click();
  await page.keyboard.type("m");
  await page.keyboard.press("Tab");
  await page.keyboard.type("n");
  await page.keyboard.press("Tab");
  await page.getByRole("group", { name: "Sets" }).getByRole("button", { name: "∩" }).click();
  const source = "If $h^{-1}k \\in H$ then k ∈ H, and $\\frac{m}{n}$∩";
  await page.keyboard.press("Control+z");
  await page.keyboard.press("Control+y");
  await page.getByRole("button", { name: "By hand" }).click();
  const pad = (await page.locator(".pad svg").boundingBox())!;
  await page.mouse.move(pad.x + 40, pad.y + 60);
  await page.mouse.down();
  await page.mouse.move(pad.x + 160, pad.y + 90, { steps: 8 });
  await page.mouse.up();
  await expect(page.locator(".pad__acts")).toBeVisible();
  const kept = async () => (await papers(page)).find((p) => p.id === `answer:${PROBLEM}`);
  await expect.poll(async () => (await kept())?.answer?.hand?.strokes.length).toBe(1);
  const record = (await kept())!;
  expect(record.answer!.source).toBe(source);
  expect(record.ask).toEqual({ page: `/atom/${PROBLEM}`, size: "proof" });
  await page.reload();
  await page.getByText("Your solution", { exact: true }).click();
  await expect(formulas).toHaveCount(4);
  await page.goto("/desk");
  await expect(page.locator(".solutions .katex")).toHaveCount(4);
  await expect(page.locator(".solutions .handview")).toBeVisible();
  await expect(page.locator(".solutions a")).toHaveAttribute("href", `/atom/${PROBLEM}`);
});

test("two windows on one page do not undo each other", async ({ page, context }) => {
  const one = await open(page, READING);
  const second = await context.newPage();
  const two = await open(second, READING);
  await page.bringToFront();
  await line(one, 300, 500);
  await expect(drawn(second)).toHaveCount(1);
  await second.bringToFront();
  await line(two, 300, 600);
  await expect(drawn(page)).toHaveCount(2);
  await kept(page, `page:${READING}`, 2);
});

test("a record from before versions is still shown, and written on", async ({ page }) => {
  await open(page, READING);
  await papers(page);
  await page.evaluate(
    (id) =>
      new Promise<void>((yes) => {
        const r = indexedDB.open("arche-study", 1);
        r.onsuccess = () => {
          const t = r.result.transaction("papers", "readwrite");
          t.objectStore("papers").put({ id, title: "Old", things: [], made: 1, changed: 1, strokes: [{ id: "old", at: "", tool: "pen", ink: "ink", size: 2.6, pts: [[300, 400, 0.5], [350, 420, 0.5], [420, 400, 0.5]] }] });
          t.oncomplete = () => (r.result.close(), yes());
        };
      }),
    `page:${READING}`,
  );
  const cdp = await open(page, READING);
  await expect(drawn(page)).toHaveCount(1);
  await line(cdp, 300, 600);
  await kept(page, `page:${READING}`, 2);
});

test("a copy is downloaded, everything is lost, and the copy brings it back", async ({ page }, info) => {
  const cdp = await open(page, READING);
  await line(cdp, 300, 500);
  await kept(page, `page:${READING}`, 1);
  const { cdp: onBoard, id } = await board(page);
  await line(onBoard, 300, 500);
  await kept(page, id, 1);
  const before = await papers(page);

  await page.goto("/desk");
  const [download] = await Promise.all([page.waitForEvent("download"), page.getByRole("button", { name: "Download a copy" }).click()]);
  expect(download.suggestedFilename()).toMatch(/^arche-\d{4}-\d\d-\d\d\.json$/);
  const file = info.outputPath("copy.json");
  await download.saveAs(file);
  expect(JSON.parse(await readFile(file, "utf8")).papers).toHaveLength(2);

  const box = page.getByLabel("The file of your copy");
  await box.setInputFiles(file);
  await expect(page.getByRole("status")).toHaveText("Everything in this copy was here already.");

  await page.getByRole("button", { name: "Throw away", exact: true }).click();
  await page.getByRole("button", { name: "Throw away for good" }).click();
  await expect(page.locator(".boards > li")).toHaveCount(0);
  await page.evaluate(
    () =>
      new Promise<void>((yes) => {
        const r = indexedDB.open("arche-study", 1);
        r.onsuccess = () => {
          const t = r.result.transaction("papers", "readwrite");
          t.objectStore("papers").clear();
          t.oncomplete = () => (r.result.close(), yes());
        };
      }),
  );
  await page.reload();
  await expect(page.getByRole("button", { name: "Download a copy" })).toBeDisabled();
  await box.setInputFiles(file);
  await expect(page.getByRole("status")).toHaveText("Your copy is back on this desk.");
  await expect(page.locator(".boards > li")).toHaveCount(1);
  expect(await papers(page)).toEqual(before);
  await open(page, READING);
  await expect(drawn(page)).toHaveCount(1);
});

test("a file that is not a copy changes nothing and says so", async ({ page }) => {
  await page.goto("/desk");
  await page.getByLabel("The file of your copy").setInputFiles({ name: "x.json", mimeType: "application/json", buffer: Buffer.from('{"papers":[]}') });
  await expect(page.getByRole("status")).toHaveText("This is not a copy from Archē.");
  expect(await papers(page)).toEqual([]);
});

test("the first page stays light, and its list is complete", async ({ page }) => {
  const home = await page.goto("/");
  // It once carried every statement of every reading, in a list that nobody saw: 4 MB.
  expect((await home!.body()).length).toBeLessThan(600_000);
  await expect(page.locator("canvas").first()).toBeVisible();
  expect(await page.locator('.listing a[href^="/read/"]').count()).toBeGreaterThan(100);
});

test("on a sharp screen a canopy of the garden answers where it stands", async ({ browser }) => {
  const context = await browser.newContext({ viewport: { width: 1280, height: 800 }, deviceScaleFactor: 2 });
  const page = await context.newPage();
  await page.goto("/?in=groups");
  const at = await page.waitForFunction(() => {
    const { plant } = window as unknown as { plant?: { anchors(): { x: number; y: number }[] } };
    return plant?.anchors().find((a) => a.x > 100 && a.x < 1180 && a.y > 120 && a.y < 700);
  });
  const { x, y } = (await at.jsonValue())!;
  await page.waitForTimeout(500);
  await page.mouse.move(x, y);
  await expect.poll(() => page.locator(".plant canvas").evaluate((c: HTMLElement) => c.style.cursor)).toBe("pointer");
  await context.close();
});

test("what is written just before the page is loaded again is kept, also if the database never got it", async ({ page }) => {
  // As when the browser ends the page first: what is asked of the database while the page goes is dropped.
  await page.addInitScript(() => {
    let gone = false;
    addEventListener("pagehide", () => (gone = true), true);
    const put = IDBObjectStore.prototype.put;
    IDBObjectStore.prototype.put = function (...x: Parameters<typeof put>) {
      if (gone) this.transaction.abort();
      return put.apply(this, x);
    };
  });
  await page.goto("/inquiry/fibres");
  const one = page.locator("#alone .write").last();
  await one.getByText("Write your work").click();
  for (const text of ["Turns of a square.", "Turns of a cube."]) {
    await one.locator(".cm-content").fill(text);
    await expect(one.getByText("Kept as you write.")).toBeVisible();
    await page.reload();
    await one.getByText("Your work", { exact: true }).click();
    await expect(one.locator(".cm-content")).toContainText(text);
  }
  const left = () => page.evaluate(() => Object.keys(localStorage).filter((k) => k.includes(":left:")));
  expect(await left()).toEqual([]);
  // Nothing is made twice of it.
  await page.goto("/desk");
  await expect(page.getByText("Another solution")).toHaveCount(0);
});
