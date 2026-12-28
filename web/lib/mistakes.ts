// A mistake that comes back, set for a page: what it says, the questions about it, and where the idea behind it is built up.
import { developments } from "./developments";
import type { DrillView } from "./drill";
import { drillOf, mistakes } from "./drills";
import { standOn } from "./next";
import { inline } from "./render";
import { pageOf } from "./study/signs";

export interface MistakeView {
  /** As HTML, like all texts here. */
  says: string;
  /** `after`: the pages that stand on the one of the question, if it uses an idea of that page. */
  ask: (DrillView & { after?: string[] })[];
  /** `under`: the pages that stand on it. Of all pages only those are named on which the mistake can show. */
  earlier: { id: string; href: string; title: string; under: string[] }[];
}

export const mistakeOf = (id: string): MistakeView => {
  const m = mistakes().find((x) => x.id === id)!;
  const pages = new Set(Object.keys(m.signs).map(pageOf));
  const under = (r: string) => [...standOn(r)].filter((x) => pages.has(x));
  return {
    says: inline(m.says),
    ask: m.ask.map((q) => ({ ...drillOf(q)!, ...(m.later?.includes(q) && { after: under(pageOf(q)) }) })),
    earlier: m.earlier.map((r) => ({ id: r, href: `/read/${r}`, title: inline(developments().get(r)!.title), under: under(r) })),
  };
};
