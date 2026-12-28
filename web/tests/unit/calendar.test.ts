import { strict as assert } from "node:assert";
import { test } from "node:test";
import { eventFile, googleLink, local, tomorrow, type Plan } from "../../lib/study/calendar.ts";

const plan: Plan = { title: "Archē: Orbits, cosets; and ".padEnd(90, "ē"), url: "https://www.arche.academy/dev/a-reading", minutes: 95, at: new Date(Date.UTC(2026, 11, 31, 22, 40)) };

test("a file that a calendar can read", () => {
  const file = eventFile(plan, new Date(Date.UTC(2026, 11, 28)));
  assert.ok(file.endsWith("END:VCALENDAR\r\n"));
  assert.doesNotMatch(file.replaceAll("\r\n", ""), /[\r\n]/);
  for (const line of file.split("\r\n")) assert.ok(Buffer.byteLength(line) <= 75, line);
  const lines = file.replaceAll("\r\n ", "").split("\r\n");
  assert.ok(lines.includes("DTSTART:20261231T224000Z"));
  // Over midnight and into the next year.
  assert.ok(lines.includes("DTEND:20270101T001500Z"));
  assert.ok(lines.includes(`SUMMARY:${plan.title.replace(",", "\\,").replace(";", "\\;")}`));
  assert.ok(lines.includes(`URL:${plan.url}`));
});

test("the same event for Google", () => {
  const q = new URL(googleLink(plan)).searchParams;
  assert.equal(q.get("text"), plan.title);
  assert.equal(q.get("dates"), "20261231T224000Z/20270101T001500Z");
});

test("offers tomorrow at the full hour, in the reader's own time", () => {
  assert.equal(local(tomorrow(new Date(2026, 11, 31, 18, 25))), "2027-01-01T18:00");
});
