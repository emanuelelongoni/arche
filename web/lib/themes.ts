// The themes of Reference: the families of each subject under a few headings, from what comes first to what rests on it.
import { plan } from "./inquiries";
import fields from "../app/way/themes.json";
import { courseFor } from "./subjectKeys";
import { subjects, type Family } from "./subjects";

const place = new Map((fields as [string, string, string[]][]).flatMap(([, , names]) => names).map((name, i) => [name, i]));
/** Families in the order of the themes; those that no theme names yet come last, as they came. */
export const inOrder = (l: Family[]): Family[] => [...l].sort((a, b) => (place.get(a.name) ?? place.size) - (place.get(b.name) ?? place.size));

export interface Shelf {
  id: string;
  title: string;
  /** The short keys of the subjects of the catalogue that stand here. */
  keys: string[];
  themes: string[];
  families: Family[];
}
/** Reference as it opens: the subjects of the plan with their themes. app/way/reference.js draws the same in the browser. */
export function shelves(): Shelf[] {
  const all = subjects().filter((s) => s.key !== "techniques");
  const techniques = subjects().flatMap((s) => (s.key === "techniques" ? [{ id: s.key, title: s.title, keys: [s.key], themes: ["What one can try, in any subject"], families: s.families }] : []));
  const shown = plan().trees.flatMap((tree) => {
    const own = all.filter((s) => courseFor.get(s.key) === tree.id);
    const families = inOrder(own.flatMap((s) => s.families));
    if (!families.length) return [];
    const has = new Set(families.map((f) => f.name));
    const themes = (fields as [string, string, string[]][]).flatMap(([t, h, names]) => (t === tree.id && names.some((n) => has.has(n)) ? [h] : []));
    return [{ id: tree.id, title: tree.title, keys: own.map((s) => s.key), themes: families.some((f) => !place.has(f.name)) ? [...themes, "Further themes"] : themes, families }];
  });
  return [...shown, ...techniques];
}
