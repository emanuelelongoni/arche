import path from "node:path";
import { readFileSync } from "node:fs";
import { parse } from "yaml";
import { ROOT, listDir } from "./repo";
import type { Written } from "./developments";

/** Ways of working, written in the form of a reading: library/guides/README.md. */
export interface Guide extends Written {
  name: string;
  purpose: string;
  status: string;
}
const DIR = "library/guides";
export const guideNames = () => listDir(DIR).flatMap((f) => (f.endsWith(".md") && f !== "README.md" ? [f.slice(0, -3)] : []));

export function guide(name: string): Guide | null {
  if (!guideNames().includes(name)) return null;
  const m = /^---\n([\s\S]*?)\n---\n([\s\S]*)$/.exec(readFileSync(path.join(ROOT, DIR, `${name}.md`), "utf8"));
  if (!m) throw new Error(`${DIR}/${name}.md has no front matter`);
  return { ...(parse(m[1]) as Omit<Guide, "name" | "source">), name, source: m[2] };
}
