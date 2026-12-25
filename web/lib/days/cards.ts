// The pictures of the three cards under each day, made from the figures of the readings they lead to: node scripts/day-art.mjs
import { readFileSync } from "node:fs";
import path from "node:path";
import type { Post } from "./days.ts";

const LIBRARY = path.join(import.meta.dirname, "..", "..", "..", "library", "developments");
export const OUT = path.join(import.meta.dirname, "..", "..", "public", "days", "cards");

/** The figure in the colours of the day, without its letters, on a ground of three to two. */
export function card(post: Post, n: number): string {
  const { grounds, line, spark } = post.cards;
  const way = post.ways[n];
  const figure = readFileSync(path.join(LIBRARY, way.href.slice("/read/".length), "figures", `${way.art}.svg`), "utf8");
  const [x, y, w, h] = /viewBox="([^"]+)"/.exec(figure)![1].split(/[\s,]+/).map(Number);
  const inside = figure.replace(/^[\s\S]*?<svg[^>]*>/, "").replace(/<\/svg>\s*$/, "").replace(/<text[\s\S]*?<\/text>\s*/g, "").trim();
  const height = Math.max(h * 1.24, (w * 1.16) / 1.5);
  const width = height * 1.5;
  const thick = height / 210;
  const n2 = (v: number) => +v.toFixed(2);
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="${[x + w / 2 - width / 2, y + h / 2 - height / 2, width, height].map(n2).join(" ")}" width="600" height="400">
<style>.a,.m{fill:${spark}}.b{fill:${line}}.c{fill:${grounds[n]};stroke:${line};stroke-width:${n2(1.6 * thick)}}.wash{fill:${line};fill-opacity:.2}.l{fill:none;stroke:${line};stroke-width:${n2(1.7 * thick)};stroke-linecap:round;stroke-linejoin:round}.h{fill:none;stroke:${line};stroke-opacity:.45;stroke-width:${n2(1.1 * thick)}}.x{fill:none;stroke:${spark};stroke-width:${n2(2.2 * thick)}}</style>
<rect x="${n2(x + w / 2 - width / 2)}" y="${n2(y + h / 2 - height / 2)}" width="${n2(width)}" height="${n2(height)}" fill="${grounds[n]}"/>
${inside}
</svg>
`;
}
