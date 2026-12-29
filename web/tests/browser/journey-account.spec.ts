import { expect, test } from "@playwright/test";
import { device, settled, signIn } from "./account";

test("the saved journey follows a reader to Home and What next on a second device", async ({ browser }) => {
  test.setTimeout(150000);
  const a = await device(browser);
  const b = await device(browser);
  const who = "journey" + Date.now();
  await signIn(a, who);
  await a.goto("/way#subjects");
  for (const id of ["analysis", "rings", "groups"]) await a.locator('[data-pick="subject-' + id + '"]').click();
  await a.locator("[data-together]").click();
  await a.locator('[data-order="one"]').click();
  await a.locator('[data-rest="subject-rings"]').click();
  await a.locator(".next [data-know]").first().click();
  const next = await a.locator(".next h2 a").first().innerText();
  await settled(a);
  await signIn(b, who);
  for (const path of ["/next", "/"]) {
    await b.goto(path);
    const card = b.locator("[data-journey]").first();
    await expect(card).toBeVisible({ timeout: 20000 });
    await expect(card.locator("h2")).toHaveText(next);
    await expect(card.locator("h2 a")).toHaveAttribute("href", /^\/read\/dev\./);
    await expect(card.locator("li")).toHaveCount(3);
    await expect(card.locator("li").nth(1)).toContainText("Resting");
    await expect(card).toContainText("One after the other");
    await expect(card.locator("li").first()).toContainText("1 of");
  }
  await b.getByRole("link", { name: "Continue your journey" }).first().click();
  await expect(b.locator('[data-wake="subject-rings"]')).toBeVisible({ timeout: 20000 });
  await expect(b.locator(".next h2 a").first()).toHaveText(next);
  await b.locator('[data-wake="subject-rings"]').click();
  await settled(b);
  await a.goto("/next");
  await expect(a.locator("[data-journey] li")).toHaveCount(3, { timeout: 20000 });
  await expect(a.locator("[data-journey]")).not.toContainText("Resting", { timeout: 20000 });
});
