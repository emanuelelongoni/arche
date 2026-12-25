// Makes the pictures of the three cards under each day, public/days/cards/<post>-<n>.svg.
//   node scripts/day-art.mjs
import { mkdirSync, writeFileSync } from "node:fs";
import path from "node:path";
import { card, OUT } from "../lib/days/cards.ts";
import { POSTS } from "../lib/days/days.ts";

mkdirSync(OUT, { recursive: true });
for (const post of Object.values(POSTS)) for (const n of [0, 1, 2]) writeFileSync(path.join(OUT, `${post.id}-${n}.svg`), card(post, n));
