import { existsSync } from "node:fs";
import path from "node:path";
import { developments } from "../../developments";
import { plainText } from "../../render";
import { ROOT, readText } from "../../repo";
import type { Plate } from "../data";
import plates from "./quilt.json";

/** Figures that say something without their words, each with the part of it that is cut out. Those not in this library are left out. */
export function quilt() {
  const out: Plate[] = [];
  for (const [reading, figure, box] of plates as [string, string, string][]) {
    const of = developments().get(reading);
    const file = ["library", "developments", reading, "figures", `${figure}.svg`];
    if (!of || !existsSync(path.join(ROOT, ...file))) continue;
    const svg = readText(...file).replace(/<text[\s\S]*?<\/text>/g, "").replace(/^[\s\S]*?<svg[^>]*>|<\/svg>\s*$/g, "").replace(/\s*\n\s*/g, "");
    out.push({ reading, title: plainText(of.title), box, svg });
  }
  return { quilt: out };
}
