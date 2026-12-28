// The larger texts that a path can hold, with what they need: for `/next`.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import { inquiries, plan } from "./inquiries";
import { inline } from "./render";
import { ROOT } from "./repo";
import type { Level, Work } from "./study/works";
import { arcs, subjects, treatises, turns, type Treatise } from "./treatises";
import { written } from "./written";

/** One entry of library/requires/<level>/<name>.yaml: what is needed, and from which chapter or section on. */
interface Need {
  reading?: string;
  atom?: string;
  from?: string;
  light?: boolean;
}

/** `at` gives the place of a page in the plan of `/next`, also of an entry that a reading shows. `own` are the readings of each inquiry there. */
export function works(at: Record<string, number>, own: Map<string, number[]>): Work[] {
  const needs = (level: Level, name: string, starts: string[], links?: string): Work["needs"] => {
    const file = path.join(ROOT, "library/requires", level, `${name}.yaml`);
    if (existsSync(file))
      return ((parse(readFileSync(file, "utf8")) as Need[] | null) ?? []).flatMap((n) => {
        const of = at[n.reading ?? n.atom ?? ""];
        // What no reading shows cannot be on a way. The text says what it needs of that kind.
        return of === undefined ? [] : [{ of, from: starts.length > 1 && n.from ? Math.max(0, starts.indexOf(n.from)) : 0, ...(n.light && { light: true }) }];
      });
    return links === undefined ? null : [...links.matchAll(/href="\/read\/([^"#]+)/g)].flatMap(([, id]) => (id in at ? [{ of: at[id], from: 0 }] : []));
  };
  const of = (names: string[]) => names.flatMap((q) => (own.has(q) ? [own.get(q)!] : []));
  const whole = (level: Level, t: Treatise, names: string[]): Work => ({
    id: `${level}:${t.name}`,
    level,
    href: `/${level}/${t.name}`,
    title: inline(t.title),
    question: inline(t.question),
    chapters: 1,
    minutes: minutes([t.opening, ...t.sections.map((s) => s.html)].join(" ").replace(/<annotation[^]*?<\/annotation>|<[^>]+>/g, " "), 0),
    of: of(names),
    needs: needs(level, t.name, [], t.needs),
  });
  const all = plan();
  return [
    ...inquiries().flatMap((q): Work[] => {
      const text = q.chapters.length ? written(q.name) : null;
      if (!text) return [];
      const tasks = text.chapters.flatMap((c) => c.blocks).filter((b) => b.type === "try").length;
      const source = readFileSync(path.join(ROOT, "library/inquiries", q.name, "text.md"), "utf8");
      return [
        {
          id: `inquiry:${q.name}`,
          level: "inquiry",
          href: `/inquiry/${q.name}`,
          title: text.plain,
          question: text.question,
          chapters: text.chapters.length,
          minutes: Math.round(minutes(source, tasks) / text.chapters.length),
          of: of([q.name]),
          needs: needs("inquiry", q.name, text.chapters.map((c) => c.plain)),
        },
      ];
    }),
    ...[...treatises().values()].map((t) => whole("treatise", t, all.trees.flatMap((x) => x.treatises).find((x) => x.id === t.plan)!.inquiries.map((q) => q.id))),
    ...[...subjects().values()].map((t) => whole("subject", t, all.trees.find((x) => x.id === t.tree)!.treatises.flatMap((x) => x.inquiries.map((q) => q.id)))),
    ...[...arcs().values()].map((t) => whole("arc", t, all.arcs.find((a) => a.id === t.name)!.steps.map(([q]) => q))),
    ...[...turns().values()].map((t) => ((u) => whole("atlas", t, [u.root, ...u.through]))(all.turns.find((u) => u.id === t.name)!)),
  ];
}
/** The speed of the readings, and some minutes for each task. */
const minutes = (text: string, tasks: number) => Math.max(5, Math.round((text.split(/\s+/).length / 110 + 4 * tasks) / 5) * 5);
