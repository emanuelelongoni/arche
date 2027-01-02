import type { Page } from "@playwright/test";

/**
 * Take the list of prerequisites away from one entry, on the way from the server to the page. Almost every entry
 * of the library has its list now, so a test of a gap must make one. The entry then leads to no reading and no
 * other entry, and carries the mark of a gap. The columns are those of `entries` in app/way/catalogue.js.
 */
export async function loseList(page: Page, id: string) {
  await page.route("**/way-data.json*", async (route) => {
    const response = await route.fetch();
    const data = await response.json();
    const entry = data.entries.find((e: unknown[]) => e[0] === id);
    entry[5] = [];
    entry[6] = [];
    entry[8] = [];
    entry[9] = 1;
    await route.fulfill({ response, json: data });
  });
}
