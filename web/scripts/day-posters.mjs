// Takes the small pictures of the posts, web/public/days/<id>.jpg, for the calendar and the days before.
// Run it against a built and started site when a post is new or looks different:
//   node scripts/day-posters.mjs http://localhost:3000 [id ...]
import { createRequire } from "node:module";
import path from "node:path";
import { FIRST, PLAN, plus } from "../lib/days/days.ts";

const { chromium } = createRequire(import.meta.url)("@playwright/test");
const [site = "http://localhost:3000", ...only] = process.argv.slice(2);
/** What to do before the picture is taken, so that it shows the post at its best. */
const before = {
  lamps: async (p) => {
    for (const n of [5, 10, 3]) await p.locator(".house__front button").nth(n).click();
  },
  pair: async (p) => {
    await p.getByLabel("Your result").fill("17");
    await p.getByRole("button", { name: "Name them" }).click();
  },
  chomp: async (p) => {
    await p.getByRole("button", { name: "Row 3, piece 4", exact: true }).click();
    await p.waitForTimeout(1500);
    await p.mouse.move(5, 5);
  },
  boxes: (p) => p.getByRole("button", { name: "Send in all hundred" }).click(),
  fifths: async (p) => {
    await p.getByRole("button", { name: "All twelve" }).click();
    await p.waitForTimeout(7000);
  },
  solid: (p) => p.getByRole("slider").fill("0.8"),
  wager: async (p) => {
    await p.getByRole("button", { name: "Not the same" }).click();
    await p.waitForTimeout(3500);
  },
};
const browser = await chromium.launch();
for (const [n, id] of PLAN.entries()) {
  if ((only.length && !only.includes(id)) || PLAN.indexOf(id) !== n) continue;
  const page = await browser.newPage({ viewport: { width: 1440, height: 760 }, deviceScaleFactor: 0.8 });
  // In the morning, when the lamp is on.
  await page.clock.install({ time: new Date(`${plus(FIRST, n)}T10:00:00`) });
  await page.goto(site);
  await page.locator(".stage").waitFor();
  await page.waitForTimeout(800);
  await before[id]?.(page);
  await page.addStyleTag({ content: ".stage__say,.top{visibility:hidden}.stage *{transition:none!important}" });
  await page.waitForTimeout(400);
  const box = await page.locator(".stage").boundingBox();
  const width = Math.min(900, box.height * 1.5);
  await page.screenshot({ path: path.join(import.meta.dirname, "..", "public", "days", `${id}.jpg`), type: "jpeg", quality: 82, clip: { x: box.x + box.width - width, y: box.y, width, height: width / 1.5 } });
  await page.close();
}
await browser.close();
