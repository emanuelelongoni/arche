import { expect, test, type Locator, type Page } from "@playwright/test";
import { open } from "./plates";

const read = (page: Page, id: string) => open(page, `/read/dev.grp.${id}`);
const plate = (page: Page, n: number) => page.locator(".plate").nth(n);
const press = (p: Locator, name: string | RegExp) => p.getByRole("button", { name, exact: true }).click();
async function keys(p: Locator, slider: string, key: string, times = 1) {
  const s = p.getByRole("slider", { name: slider, exact: true });
  await s.focus();
  for (let i = 0; i < times; i++) await s.press(key);
}

test("coins, and two orders that go on through the text", async ({ page }) => {
  await read(page, "foundations.subgroups-of-z.least-element");
  await expect(plate(page, 0).locator(".big")).toHaveText("Exactly the multiples of 2 can be paid.");
  await keys(plate(page, 0), "The first coin", "ArrowRight");
  await expect(plate(page, 0).locator(".big")).toHaveText("Every amount can be paid.");
  await read(page, "foundations.order-of-commuting-product.two-orders");
  await expect(plate(page, 0)).toContainText("This is not even the least common multiple of 12 and 6, which is 12.");
  await press(plate(page, 0), "3 + 4 modulo 12");
  await expect(plate(page, 0)).toContainText("This is the product 4 · 3.");
  await expect(plate(page, 2)).toContainText("So only 12 is left: the two orders decide.");
});

test("a group doubles, and a number is refused because it would give everything", async ({ page }) => {
  await read(page, "foundations.exponent-two-abelian.which-rules");
  const p = plate(page, 2);
  for (const x of ["0001", "0010", "0100", "1000"]) await press(p, x);
  await expect(p.locator(".big")).toHaveText("1, 2, 4, 8, 16, and this is the whole group.");
  await press(p, "the permutations of 1, 2, 3");
  await press(p, "(1 2)");
  await press(p, "(1 3)");
  await expect(p).toContainText("But they are not closed");
});

test("counting, factorising, generating", async ({ page }) => {
  await read(page, "foundations.cyclic-by-counting.counts");
  await press(plate(page, 0), "residues, added");
  await expect(plate(page, 0).locator(".big")).toHaveText("No frame is empty: the group is cyclic.");
  await press(plate(page, 1), "2 modulo 15");
  await expect(plate(page, 1)).toContainText("Modulo 15 no unit passes.");
  await read(page, "foundations.primary-factorisation-of-element.one-prime-each");
  await expect(plate(page, 1).locator(".big")).toHaveText("g = g15 · g10 · g6");
  await keys(plate(page, 1), "The order of g", "ArrowRight", 2);
  await expect(plate(page, 1).locator(".big")).toHaveText("g cannot be cut.");
  await read(page, "foundations.primitive-root-mod-p.units-of-a-prime");
  await press(plate(page, 0), "x² − 1 modulo 7");
  await expect(plate(page, 0).locator(".big")).toHaveText("x² − 1 has 2 roots modulo 7.");
});

test("names are exchanged until the tables fit, and a wish for a kernel", async ({ page }) => {
  await read(page, "homs.isomorphism.what-is-kept");
  await expect(plate(page, 0).locator(".big")).toHaveText("9 of 16 products fit.");
  await plate(page, 0).locator(".match button").nth(2).click();
  await plate(page, 0).locator(".match button").nth(3).click();
  await expect(plate(page, 0)).toContainText("isomorphism");
  await read(page, "homs.kernel.which-subgroups");
  await press(plate(page, 1), "Add what must come along");
  await expect(plate(page, 1).locator(".big")).toHaveText("This wish can be fulfilled.");
});

test("one homomorphism of the reader, its fibres, and two dials", async ({ page }) => {
  await read(page, "homs.first-isomorphism.dividing-out-the-kernel");
  await keys(plate(page, 1), "The factor s", "ArrowLeft");
  await expect(plate(page, 1).locator(".big")).toHaveText("12 = 1 · 12: the kernel has 1 element, the image 12.");
  await read(page, "homs.maps-from-cyclic.one-choice");
  await expect(plate(page, 0)).toContainText("So 0 would have two values, 0 and 12.");
  await press(plate(page, 1), "3");
  await expect(plate(page, 0).locator(".big")).toHaveText("This is a homomorphism.");
  await read(page, "homs.correspondence.subgroups-of-a-quotient");
  await expect(plate(page, 0).locator(".big")).toHaveText("2 elements went down, and 4 come up.");
});

test("closed sets of the reader go on into the next plate, and lamps", async ({ page }) => {
  await read(page, "order.closure-operator.rubber-band");
  await press(plate(page, 0), "{1, 2, 3}, closed");
  await expect(plate(page, 0).getByRole("button", { name: "{1, 2, 3}, not closed", exact: true })).toBeVisible();
  await press(plate(page, 0), "Add what is missing");
  await expect(plate(page, 2)).toContainText("make more together");
  await expect(plate(page, 0).locator(".big")).toHaveText("Every set has a smallest closed set around it.");
  await read(page, "order.complete-lattice.wall-of-lamps");
  await expect(plate(page, 0).locator(".big")).toHaveText("They flash together exactly when lamp 12 flashes.");
  await press(plate(page, 0), "Lamp 0");
  await expect(plate(page, 0).locator(".big")).toHaveText("They flash together exactly when lamp 0 flashes.");
});

test("a drawing of subgroups without names belongs to two groups", async ({ page }) => {
  await read(page, "order.subgroup-lattice.hidden-names");
  await press(plate(page, 0), "Show a group");
  await expect(plate(page, 0)).toContainText("Now you see the residues modulo 12");
  await press(plate(page, 0), "Show another group");
  await expect(plate(page, 0)).toContainText("The same drawing belongs to the residues modulo 12.");
});
