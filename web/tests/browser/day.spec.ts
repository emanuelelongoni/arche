import { expect, test, type Page } from "@playwright/test";
import { device, settled, signIn } from "./account";

const heading = (page: Page) => page.locator("main h1");
const at = async (page: Page, time: string) => page.clock.install({ time: new Date(time) });

test.use({ timezoneId: "Europe/Rome", viewport: { width: 1280, height: 800 } });

test("the daily address follows local time, including the calendar, story bookmarks and midnight", async ({ page }) => {
  await signIn(page, "calendar");
  await at(page, "2026-12-27T23:58:00+01:00");
  const catalogues: string[] = [];
  page.on("request", (r) => { if (r.url().endsWith("/way-data.json")) catalogues.push(r.url()); });
  await page.goto("/#story");
  await expect(page).toHaveURL("/day#story");
  await expect(page.locator(".story h2")).toBeInViewport();
  expect(catalogues).toHaveLength(0);
  await page.getByRole("button", { name: "Close the story" }).click();
  await expect(page).toHaveURL("/day");
  await page.getByRole("link", { name: /The day before/ }).click();
  await expect(page).toHaveURL("/day/2026-12-26");
  await expect(page.getByRole("link", { name: /The day after/ })).toHaveAttribute("href", "/day");
  await page.getByRole("button", { name: "Saturday 26 December" }).click();
  await page.getByRole("link", { name: /Sunday 27 December/ }).click();
  await expect(page).toHaveURL("/day");
  await expect(heading(page)).toHaveText(/Every window/);
  await page.clock.fastForward("03:00");
  await expect(heading(page)).toHaveText(/The black triangle/);
  await page.getByRole("link", { name: "Archē, to the front page" }).click();
  await expect(page.locator("#main canvas[role]")).toBeVisible();
});

test("the page turns at midnight where the reader is, but not under their hands", async ({ page }) => {
  await at(page, "2026-12-27T23:58:00+01:00");
  await page.goto("/");
  await expect(heading(page)).toHaveText(/Every window/);
  await page.clock.fastForward("03:00");
  await expect(heading(page)).toHaveText(/The black triangle/);
  await page.getByRole("button", { name: "Cut it up" }).click();
  await page.clock.fastForward("24:00:00");
  await expect(page.getByText("A new day has begun.")).toBeVisible();
  await expect(heading(page)).toHaveText(/The black triangle/);
  await page.getByRole("button", { name: "Turn the page" }).click();
  await expect(heading(page)).toHaveText(/You and your friend/);
});

test("a past day is found in the calendar, and a day to come is not shown", async ({ page }) => {
  await at(page, "2026-12-29T12:00:00+01:00");
  await page.goto("/");
  await page.getByRole("button", { name: "Tuesday 29 December" }).click();
  const sheet = page.getByRole("dialog", { name: "Choose a day" });
  await expect(sheet.getByRole("link")).toHaveCount(5);
  await sheet.getByRole("link", { name: /Friday 25 December/ }).click();
  await expect(page).toHaveURL(/\/day\/2026-12-25$/);
  await expect(heading(page)).toHaveText(/Every step goes up/);
  expect((await page.goto("/day/2199-01-01"))!.status()).toBe(404);
  expect((await page.goto("/day/2026-12-24"))!.status()).toBe(404);
});

test("whoever wants their own work first gets it, where they were, and still finds the day", async ({ page }) => {
  await page.goto("/read/dev.grp.cosets.lagrange.equal-cosets");
  await page.waitForTimeout(300);
  await page.goto("/");
  await expect(page.getByText("You were reading")).toBeVisible();
  await page.getByLabel("My own work first").check();
  await expect(page.getByText("Go on where you were")).toBeVisible();
  await expect(page.locator(".stage")).toHaveCount(0);
  await page.reload();
  await expect(page.getByText("Go on where you were")).toBeVisible();
  await page.locator(".today").click();
  await expect(page.locator(".stage")).toBeVisible();
  await page.goto("/");
  await page.getByLabel("Only my own work").check();
  await expect(page.locator(".today")).toHaveCount(0);
  await expect(page.getByRole("link", { name: "The page of the day" })).toBeVisible();
});

test("a guest preference can still follow an account but cannot hide the daily picture or replace Find your way", async ({ browser }) => {
  const mac = await device(browser);
  await mac.goto("/read/dev.grp.cosets.lagrange.equal-cosets");
  await expect.poll(() => mac.evaluate(() => localStorage.getItem("arche-trail"))).toBeTruthy();
  await mac.goto("/");
  await mac.getByLabel("Only my own work").check();
  await expect.poll(() => mac.evaluate(() => localStorage.getItem("arche-opens-owed"))).toBeNull();
  await signIn(mac, "door");
  await mac.getByRole("button", { name: "Move it into my account" }).click();
  await expect(mac.getByText("It is in your account now.")).toBeVisible();
  await settled(mac);
  const pad = await device(browser);
  await signIn(pad, "door");
  await pad.goto("/day");
  await expect(pad.locator("html")).toHaveAttribute("data-door", "only");
  await expect(pad.locator(".stage h1")).toBeVisible();
  await pad.goto("/");
  await expect(pad.locator("#main h1")).toHaveText("What do you want to understand?");
  await expect(pad.locator(".door")).toHaveCount(0);
});

test("an old address of the crown leads to the map", async ({ page }) => {
  await page.goto("/?in=fibres");
  await expect(page).toHaveURL(/\/map\?in=fibres/);
});

test("anything can be reached by its name from any page", async ({ page }) => {
  await page.goto("/read/dev.grp.cosets.lagrange.equal-cosets");
  await page.keyboard.press("Control+k");
  const box = page.getByRole("dialog", { name: "Go to" });
  await box.getByRole("searchbox").fill("Lagrange");
  await box.getByRole("link", { name: /Lagrange/ }).first().click();
  await expect(box).toHaveCount(0);
  // The first page of an atom that a fresh server opens takes several seconds on a slow machine.
  await expect(page).not.toHaveURL(/lagrange\.equal-cosets$/, { timeout: 20_000 });
});

test("the days fit on a phone", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  for (const day of [25, 26, 27, 28, 29, 30, 31]) {
    await page.clock.setFixedTime(new Date(`2026-12-${day}T12:00:00+01:00`));
    await page.goto("/");
    await expect(page.locator(".stage h1")).toBeVisible();
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth), `${day}`).toBeLessThanOrEqual(0);
  }
});

test("nothing in the header lies on something else, on a phone and on a small tablet", async ({ page }) => {
  for (const width of [360, 390, 600, 768, 1024])
    for (const path of ["/", "/map", "/desk", "/library", "/find", "/read/dev.grp.actions.torsor.points-without-origin", "/plan/groups"]) {
      await page.setViewportSize({ width, height: 700 });
      await page.goto(path);
      await expect(page.locator(".top").first()).toBeVisible();
      const over = await page.locator(".top").first().evaluate((top) => {
        const seen = [...top.querySelectorAll("a, button, input")].map((e) => ({ name: e.textContent || e.getAttribute("aria-label"), box: e.getBoundingClientRect() })).filter((e) => e.box.width > 0);
        return seen.flatMap((a, i) => seen.slice(i + 1).filter((b) => a.box.right - b.box.left > 1 && b.box.right - a.box.left > 1 && a.box.bottom - b.box.top > 1 && b.box.bottom - a.box.top > 1).map((b) => `${a.name} / ${b.name}`));
      });
      expect(over, `${path} at ${width}`).toEqual([]);
    }
});

test("the first day tells its story, and what can be tried in it works", async ({ page }) => {
  await page.goto("/day/2026-12-25");
  await page.getByRole("link", { name: "Read the story" }).click();
  await expect(page.getByRole("heading", { name: "Right everywhere, wrong as a whole" })).toBeInViewport();
  await page.getByRole("button", { name: "Set São Paulo three hours back" }).click();
  await expect(page.locator(".clocks .is-wrong")).toHaveCount(2);
  await expect(page.locator(".clocks").getByRole("status")).toContainText("24 hours");
  await page.getByLabel("Walk round it").fill("0.4");
  await page.getByRole("button", { name: "Break it somewhere else" }).click();
  await page.getByRole("button", { name: "Close it" }).click();
  await expect(page.getByRole("button", { name: "Close it" })).toHaveCount(0);
  await expect(page.locator(".day-ways li")).toHaveCount(3);
  await expect(page.locator(".day-ways a").first()).toHaveAttribute("href", /^\/read\//);
});

test("the story opens on a press, at its own address too, and closes again", async ({ page }) => {
  await at(page, "2026-12-26T10:00:00");
  await page.goto("/");
  await expect(page.locator(".face")).toBeVisible();
  await expect(page.locator(".story")).toHaveCount(0);
  await page.getByRole("link", { name: "Read the story" }).click();
  await expect(page.locator(".story h2")).toBeInViewport();
  await page.goBack();
  await expect(page.locator(".story")).toHaveCount(0);
  await page.goto("/day/2026-12-25#story");
  await expect(page.locator(".story h2")).toBeInViewport();
  await page.getByRole("button", { name: "Close the story" }).click();
  await expect(page.locator(".story")).toHaveCount(0);
  await expect(page).toHaveURL(/2026-12-25$/);
  await expect(page.getByRole("link", { name: "Read the story" })).toBeFocused();
});
test("the small map follows one finger, up and down too, and beside it the page scrolls", async ({ browser }) => {
  const page = await (await browser.newContext({ viewport: { width: 390, height: 844 }, hasTouch: true })).newPage();
  await page.goto("/day/2026-12-26");
  const canvas = page.locator(".stage__art canvas");
  await expect(canvas).toHaveAttribute("data-at", /./);
  const at = async () => (await canvas.getAttribute("data-at"))!.split(" ").map(Number);
  const box = (await canvas.boundingBox())!;
  const cdp = await page.context().newCDPSession(page);
  const touch = (type: string, ...points: number[][]) =>
    cdp.send("Input.dispatchTouchEvent", { type: type as "touchStart", touchPoints: points.map(([x, y], id) => ({ x: box.x + x * box.width, y: box.y + y * box.height, id })) });
  const [x, y] = await at();
  await touch("touchStart", [x, y]);
  for (let k = 1; k <= 8; k++) await touch("touchMove", [x, y - 0.01 * k]);
  // A second finger changes nothing.
  await touch("touchStart", [x, y - 0.08], [x + 0.1, y]);
  await touch("touchMove", [x, y - 0.1], [x + 0.1, y]);
  await expect.poll(async () => Math.abs((await at())[1] - (y - 0.1)) < 0.01).toBe(true);
  expect(Math.abs((await at())[0] - x)).toBeLessThan(0.01);
  await touch("touchEnd");
  expect(await page.evaluate(() => scrollY)).toBe(0);
  const before = await at();
  await touch("touchStart", [0.04, 0.95]);
  for (let k = 1; k <= 10; k++) await touch("touchMove", [0.04, 0.95 - 0.04 * k]);
  await touch("touchEnd");
  await expect.poll(() => page.evaluate(() => scrollY)).toBeGreaterThan(20);
  expect(await at()).toEqual(before);
});

test("on the second day a key pressed often enough forgets where it began", async ({ page }) => {
  await at(page, "2026-12-26T10:00:00");
  await page.goto("/");
  await page.getByRole("link", { name: "Read the story" }).click();
  const row = page.locator(".cosine li");
  for (const start of ["3", "-1987"]) {
    await page.getByLabel("A number").fill(start);
    for (let i = 0; i < 7; i++) await page.getByRole("button", { name: "ten times" }).click();
    await expect(row.last()).toHaveText(/70\s*0\.739085133/);
  }
  await page.getByLabel("A number").fill("x");
  await expect(page.getByRole("button", { name: "ten times" })).toBeDisabled();
});

test("on the third day seven lamps say which of them was switched", async ({ page }) => {
  await at(page, "2026-12-27T10:00:00");
  await page.goto("/");
  await page.getByRole("link", { name: "Read the story" }).click();
  const figure = page.locator(".seven");
  await figure.getByRole("button", { name: "Lamp 2" }).click();
  await figure.getByRole("button", { name: "The message is written" }).click();
  for (const i of [6, 1, 4]) {
    await figure.getByRole("button", { name: `Lamp ${i}` }).focus();
    await page.keyboard.press("Enter");
    await expect(figure.locator(".is-found")).toHaveAttribute("aria-label", new RegExp(`Lamp ${i}`));
    await figure.getByRole("button", { name: "Put it right" }).click();
    await expect(figure.locator(".is-odd")).toHaveCount(0);
  }
});

test("every day has its story, with its sources, and it fits on a phone", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  for (const [date, title] of [
    ["2026-12-26", ""],
    ["2026-12-27", ""],
    ["2026-12-28", "Where the seven comes from"], // stories/Seventh
    ["2026-12-29", "The debt that is never paid"], // stories/Wager
    ["2026-12-30", "“I see it, but I don’t believe it”"], // stories/Pair
    ["2026-12-31", "Two full turns"], // stories/Solid
    ["2027-01-01", "Half on"], // stories/Midnight
    ["2027-01-02", "The thirtieth of February"], // stories/Names
    ["2027-01-03", "The stolen answer"], // stories/Chomp
    ["2027-01-04", "A quarter of a semitone"], // stories/Fifths
    ["2027-01-05", "The longest loop"], // stories/Boxes
    ["2027-01-06", "There and back"], // stories/Nails
  ]) {
    await page.clock.setFixedTime(new Date(`${date}T12:00:00+01:00`));
    await page.goto("/");
    await page.getByRole("link", { name: "Read the story" }).click();
    await expect(page.locator("#story-title")).toContainText(title);
    await expect(page.getByRole("heading", { name: "Where this comes from" })).toBeVisible();
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth), date).toBeLessThanOrEqual(0);
    // From the 29th on every story has several pictures, each with words for those who can't see it.
    if (date > "2026-12-28") {
      expect(await page.locator(".plate").count(), date).toBeGreaterThanOrEqual(4);
      expect(await page.locator('.plate svg[role="img"]:not([aria-label=""])').count(), date).toBe(await page.locator(".plate").count());
    }
  }
});

test("the sum of the wager can be steered, and cards round a corner say which solid they make", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2026-12-29T12:00:00+01:00"));
  await page.goto("/");
  await page.getByRole("link", { name: "Read the story" }).click();
  await page.locator(".target input").fill("-1");
  await expect(page.locator(".target dd").last()).toHaveText(/^−(1\.00|0\.99)/);
  await page.clock.setFixedTime(new Date("2026-12-31T12:00:00+01:00"));
  await page.goto("/");
  await page.getByRole("link", { name: "Read the story" }).click();
  const corner = page.locator(".corner");
  await corner.getByRole("button", { name: "pentagons" }).click();
  await expect(corner.getByRole("status")).toContainText("20 corners and 12 faces: the dodecahedron");
  await corner.getByRole("button", { name: "hexagons" }).click();
  await expect(corner.getByRole("status")).toContainText("No gap");
});

test("the conjuror answers from the open table too, and says which results are too large", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2026-12-30T12:00:00+01:00"));
  await page.goto("/");
  await page.getByRole("button", { name: "How is it done?" }).click();
  await page.getByLabel("Your result").fill("44");
  await page.getByRole("button", { name: "Name them" }).click();
  await expect(page.locator(".bill__pair b")).toHaveText(["8", "0"]);
  await page.getByLabel("Your result").fill("1000000000001");
  await page.getByRole("button", { name: "Name them" }).click();
  await expect(page.getByText("reads results up to a million million")).toBeVisible();
});

test("the days of the calendar page end where they are said to end", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2027-01-02T12:00:00+01:00"));
  await page.goto("/");
  const day = page.getByLabel("Your birthday, or any day");
  await day.fill("2099-12-30");
  await page.getByRole("button", { name: "A day later" }).click();
  await expect(day).toHaveValue("2099-12-31");
  await expect(page.getByRole("button", { name: "A day later" })).toBeDisabled();
});

test("a triangle that is too thin shows no pieces, and the page says so; no corner goes behind the words", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2026-12-28T12:00:00+01:00"));
  await page.goto("/");
  await page.getByRole("button", { name: "Cut it up" }).click();
  await expect(page.getByText("Seven pieces of the same area")).toBeVisible();
  for (const n of [1, 2, 3]) {
    await page.getByRole("button", { name: `Corner ${n}` }).focus();
    for (let i = 0; i < 45; i++) await page.keyboard.press("ArrowDown");
  }
  await expect(page.getByText("too thin or too small to show the pieces")).toBeVisible();
  const [from, words] = [await page.getByRole("button", { name: "Corner 1" }).boundingBox(), await page.locator(".stage__say").boundingBox()];
  await page.mouse.move(from!.x + from!.width / 2, from!.y + from!.height / 2);
  await page.mouse.down();
  await page.mouse.move(words!.x + 60, words!.y + 60, { steps: 5 });
  await page.mouse.up();
  expect((await page.getByRole("button", { name: "Corner 1" }).boundingBox())!.x).toBeGreaterThanOrEqual(words!.x + words!.width - 1);
});

test("the story opens also for somebody who presses before the page has woken up", async ({ page }) => {
  await (await page.context().newCDPSession(page)).send("Emulation.setCPUThrottlingRate", { rate: 6 });
  await page.clock.setFixedTime(new Date("2026-12-27T12:00:00+01:00"));
  for (const wait of [0, 400, 800, 1000]) {
    await page.goto("/", { waitUntil: "commit" });
    await page.waitForTimeout(wait);
    await page.getByRole("link", { name: "Read the story" }).click();
    await expect(page.locator("#story-title"), `after ${wait} ms`).toBeVisible();
    await page.waitForTimeout(500);
    await expect(page.locator("#story-title"), `still, after ${wait} ms`).toBeVisible();
  }
});

test("a guest choice is kept even when the page is left before anything could be stored", async ({ page }) => {
  await page.goto("/read/dev.grp.cosets.lagrange.equal-cosets");
  await expect.poll(() => page.evaluate(() => localStorage.getItem("arche-trail"))).toBeTruthy();
  // On the front page the browser's own store never opens.
  await page.addInitScript(() => {
    if (location.pathname === "/") indexedDB.open = () => ({}) as IDBOpenDBRequest;
  });
  await page.goto("/");
  await page.getByLabel("Only my own work").check();
  await page.goto("/desk");
  await expect.poll(() => page.evaluate(() => localStorage.getItem("arche-opens-owed"))).toBeNull();
  const kept = await page.evaluate(async () => {
    const db = await new Promise<IDBDatabase>((yes) => (((r) => (r.onsuccess = () => yes(r.result)))(indexedDB.open("arche-study"))));
    return new Promise((yes) => ((r) => (r.onsuccess = () => yes(r.result?.kind)))(db.transaction("papers").objectStore("papers").get("set:door")));
  });
  expect(kept).toBe("only");
});

test("the page loses its bar of chocolate to whoever follows its advice, and wins when it begins", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2027-01-03T12:00:00+01:00"));
  await page.goto("/");
  const told = page.locator(".stage__told");
  await page.getByLabel("The bar").selectOption("3 by 4");
  for (let i = 0; i < 12 && !/You have won/.test((await told.textContent()) ?? ""); i++) {
    await page.getByRole("button", { name: "Show me a bite that wins" }).click();
    await page.getByRole("button", { name: /this bite wins/ }).first().click();
    await expect(told).toHaveText(/Your turn|You have won/);
  }
  await expect(told).toHaveText(/You have won/);
  await page.getByRole("button", { name: "A new bar" }).click();
  await page.getByRole("button", { name: "Let the page begin" }).click();
  await expect(told).toHaveText(/Your turn/);
  await expect(page.getByRole("button", { name: "Can I still win?" })).toBeVisible();
});

test("the calendar page stands beside the words, also on a tablet held upright", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2027-01-02T12:00:00+01:00"));
  for (const width of [821, 834, 900, 1024, 1194, 1440]) {
    await page.setViewportSize({ width, height: 1112 });
    await page.goto("/");
    await expect(page.locator(".leaf").last()).toContainText("2027");
    const words = (await page.locator(".stage__say").boundingBox())!;
    for (const part of await page.locator(".leaf, .almanac__names button").all()) {
      const box = (await part.boundingBox())!;
      expect(box.x, `${width}`).toBeGreaterThanOrEqual(words.x + words.width);
      expect(box.x + box.width, `${width}`).toBeLessThanOrEqual(width);
    }
    expect(await page.locator(".leaf").evaluateAll((all) => all.every((leaf) => leaf.scrollWidth <= leaf.clientWidth)), `${width}`).toBe(true);
  }
});

test("a hundred people are sent in, and one of them follows the numbers", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2027-01-05T12:00:00+01:00"));
  await page.goto("/");
  // To look at a single way after a game doesn't make a new game of the same arrangement.
  await page.getByRole("button", { name: "Send in all hundred" }).click();
  await expect(page.locator(".stage__told")).toContainText("The longest loop has 22 boxes");
  await page.getByRole("button", { name: /^Box 1,/ }).click();
  // Without chance the next arrangement is a single loop.
  await page.evaluate(() => void (Math.random = () => 0));
  await page.getByRole("button", { name: "Another game" }).click();
  await expect(page.locator(".stage__told")).toContainText("The longest loop has 100 boxes");
  await expect(page.locator(".stage__told")).toContainText("Games so far: 2.");
  await page.getByRole("button", { name: "Close the boxes" }).click();
  await page.getByRole("button", { name: "Box 1", exact: true }).click();
  await expect(page.locator(".stage__told")).toHaveText(/Number 1 has found itself|Fifty boxes are open/, { timeout: 12000 });
  await page.getByRole("button", { name: "A thousand games" }).click();
  await expect(page.locator(".stage__told")).toContainText("Games so far: 1,002. Won: ");
});

test("the star of fifths closes when the gap is shared", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2027-01-04T12:00:00+01:00"));
  await page.goto("/");
  await page.getByRole("button", { name: "All twelve" }).click();
  await expect(page.locator(".stage__told")).toContainText("23.5 hundredths", { timeout: 12000 });
  await page.getByRole("slider").fill("1");
  await expect(page.locator(".stage__told")).toContainText("The star is closed");
});

test("the picture falls when either nail is pulled, and one can wind such a cord", async ({ page }) => {
  await page.clock.setFixedTime(new Date("2027-01-06T12:00:00+01:00"));
  await page.goto("/");
  const down = page.locator(".hanging__picture.is-down");
  for (const side of ["left", "right"]) {
    await expect(down).toHaveCount(0);
    await page.getByRole("button", { name: `Pull the ${side} nail` }).click();
    await expect(down).toHaveCount(1);
    await page.getByRole("button", { name: `Put the ${side} nail back` }).click();
  }
  await page.getByLabel("The cord").selectOption("the usual way");
  await page.getByRole("button", { name: "Pull the left nail" }).click();
  await expect(page.getByText("The right nail holds it alone.")).toBeVisible();
  await page.getByLabel("The cord").selectOption("wind it yourself");
  for (const turn of ["Right nail, clockwise", "Left nail, clockwise", "Right nail, anticlockwise", "Left nail, anticlockwise"]) await page.getByRole("button", { name: turn, exact: true }).click();
  await expect(page.getByText("This cord does it")).toBeVisible();
});
