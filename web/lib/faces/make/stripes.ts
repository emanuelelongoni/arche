import { titled } from "../../repo";
import { listed } from "../../subjectKeys";
import { membersOf, subjects } from "../../subjects";
import type { Stripes } from "../data";

/** Every subject with its families, and how many entries each has: definitions, statements, examples and false claims. */
export function stripes() {
  const names = new Set(titled().map((a) => a.id));
  const out: Stripes = subjects()
    .filter((s) => listed(s.key))
    .map((s) => ({
      title: s.title,
      families: s.families.flatMap((f) => {
        const { main, examples, falseClaims } = membersOf(f.name);
        const many = [...main, ...examples, ...falseClaims].filter((id) => names.has(id)).length;
        return many ? [{ name: f.name, title: f.title, many }] : [];
      }),
    }))
    .filter((s) => s.families.length > 1);
  return { stripes: out };
}
