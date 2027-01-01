// Two looks at the site as it stands online, for the daily round (docs/agents/live-findings.md). No account is needed.
//   node scripts/live.mjs                      asks for one page of each kind, slowly, and says what answers badly
//   node scripts/live.mjs where <file:l:c> …   says which line of ours stands at a place that the report of an error names
import { SourceMap } from "node:module";

const SITE = process.env.ARCHE_SITE ?? "https://www.arche.academy";
/** One page of each kind, and a word that must stand in it. Few and one by one: many at once look like an attack to Vercel. */
const PAGES = [
  ["/", "Arch"],
  ["/read/dev.grp.cosets.lagrange.equal-cosets", "coset"],
  ["/atom/grp.cosets.lagrange", "Lagrange"],
  ["/library", "/family/"],
  ["/next", "<main"],
  ["/map", "<main"],
  ["/api/find?q=lagrange", "agrange"],
  ["/api/account", '"on":true'],
];
/** A first answer slower than this is worth a look, a second one always: then no server has just started. */
const SLOW = [2500, 800];

const [what, ...places] = process.argv.slice(2);
if (what === "where") {
  for (const place of places) {
    const [, file, line, column] = /^((?:[\w~.-]+\/)*[\w~.-]+\.js):(\d+):(\d+)$/.exec(place) ?? [];
    if (!file) {
      console.log(`${place}: not a place in a file`);
      continue;
    }
    const from = new URL(`/_next/static/${file}`, SITE);
    const code = await (await fetch(from)).text();
    // The file names its map in its last line.
    const named = /\/\/# sourceMappingURL=([\w~.-]+\.map)\s*$/.exec(code)?.[1];
    const r = named ? await fetch(new URL(named, from)) : { ok: false, status: "none named" };
    if (!r.ok) {
      // On the site the maps are only for who is signed in to Vercel ("Protected Source Maps"). Names of properties and words stay as we wrote them, so the code itself can be searched for.
      const here = code.split("\n")[line - 1]?.slice(Math.max(0, column - 121), +column + 80);
      console.log(`${place}: no map (${r.status})${here && named ? `. Search our code for what stands there:\n  ${here}` : ". The file is of another release: read it from the build of the commit that the report names."}`);
      continue;
    }
    const map = await r.json();
    // Turbopack joins the maps of several pieces into one with sections.
    const all = (map.sections ?? [{ offset: { line: 0, column: 0 }, map }]).filter((s) => s.offset.line < line - 1 || (s.offset.line === line - 1 && s.offset.column <= column - 1));
    if (!all.length) {
      console.log(`${place}: nothing of ours stands there`);
      continue;
    }
    const { offset, map: own } = all.at(-1);
    const at = new SourceMap(own).findEntry(line - 1 - offset.line, column - 1 - (line - 1 === offset.line ? offset.column : 0));
    console.log(`${place}: ${at.originalSource ? `${at.originalSource.replace(/^.*?\[project\]\//, "")}:${at.originalLine + 1}:${at.originalColumn + 1}` : "nothing of ours stands there"}`);
  }
} else {
  let bad = 0;
  for (const [page, word] of PAGES) {
    const said = [];
    let fault = "";
    for (const most of SLOW) {
      const t = performance.now();
      try {
        const r = await fetch(SITE + page, { signal: AbortSignal.timeout(30_000) });
        const text = await r.text();
        const ms = Math.round(performance.now() - t);
        said.push(`${ms} ms`);
        if (r.status !== 200) fault ||= `status ${r.status}`;
        else if (!text.includes(word)) fault ||= `without "${word}"`;
        else if (ms > most) fault ||= "slow";
      } catch (e) {
        said.push("-");
        fault ||= e.name;
      }
      await new Promise((go) => setTimeout(go, 1000));
    }
    if (fault) bad++;
    console.log(`${fault ? "LOOK" : "ok  "} ${page}: ${said.join(", ")}${fault ? `, ${fault}` : ""}`);
  }
  process.exitCode = bad ? 1 : 0;
}
