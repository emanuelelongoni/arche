import { existsSync } from "node:fs";
import path from "node:path";
import { developments } from "../../developments";
import { plainText } from "../../render";
import { ROOT, readText } from "../../repo";
import type { Plate } from "../data";
import plates from "./quilt.json";

/** One figure without its words, or null if this library does not have it. `box` is the part of it that is cut out. */
export function plate(reading: string, figure: string, box: string): Plate | null {
  const of = developments().get(reading);
  const file = ["library", "developments", reading, "figures", `${figure}.svg`];
  if (!of || !existsSync(path.join(ROOT, ...file))) return null;
  const svg = readText(...file).replace(/<text[\s\S]*?<\/text>/g, "").replace(/^[\s\S]*?<svg[^>]*>|<\/svg>\s*$/g, "").replace(/\s*\n\s*/g, "");
  return { reading, title: plainText(of.title), box, svg };
}

/** Figures that say something without their words. */
export const quilt = () => ({ quilt: (plates as [string, string, string][]).flatMap(([reading, figure, box]) => plate(reading, figure, box) ?? []) });
