// Weighs what `next build` made: for each function of the server, the files that it takes along. Unless a
// setting allows more, Vercel refuses a function of more than 250 MB, and the search grows with the library, so the build warns well before that.
// It never fails the build. Usage: node scripts/weigh.mjs [folder of the build]
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import path from "node:path";

const MOST = 250;
const WARN = 0.8 * MOST;
const server = path.join(process.argv[2] ?? ".next", "server", "app");

const functions = readdirSync(server, { recursive: true })
  .filter((f) => f.endsWith(".nft.json"))
  .map((f) => {
    const list = path.join(server, f);
    const { files } = JSON.parse(readFileSync(list, "utf8"));
    const own = list.replace(/\.nft\.json$/, "");
    const all = new Set([own, ...files.map((x) => path.resolve(path.dirname(list), x))].map((x) => path.resolve(x)));
    const sizes = [...all].filter((x) => existsSync(x)).map((x) => [statSync(x), x]).filter(([s]) => s.isFile()).map(([s, x]) => [s.size / 1e6, x]);
    return { name: "/" + f.replace(/\/?(route|page)\.js\.nft\.json$/, ""), size: sizes.reduce((n, [s]) => n + s, 0), sizes };
  })
  .sort((a, b) => b.size - a.size);

if (!functions.length) throw new Error(`no functions under ${server}: has next build run?`);
const [heaviest] = functions;
console.log(`the heaviest function, ${heaviest.name}, has ${heaviest.size.toFixed(0)} MB of the ${MOST} that Vercel allows`);
for (const { name, size, sizes } of functions.filter((f) => f.size >= WARN)) {
  const most = sizes.sort((a, b) => b[0] - a[0]).slice(0, 5).map(([s, x]) => `${path.basename(x)} ${s.toFixed(0)}`);
  const text = `${name} has ${size.toFixed(0)} MB, and Vercel refuses more than ${MOST} unless a setting allows it. What to do before the library grows much more: "The search" in web/README.md. The largest, in MB: ${most.join(", ")}`;
  // On GitHub this form puts the warning on the page of the run.
  console.warn(process.env.GITHUB_ACTIONS ? `::warning title=A function nears the limit of Vercel::${text}` : `Warning: ${text}`);
}
