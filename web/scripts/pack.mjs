// Puts the atoms, the plan and the index of the search into web/.pack, for a server that has no library beside it.
// See lib/repo.ts, lib/inquiries.ts and lib/search.
import "./hooks.mjs";
import { rmSync, writeFileSync } from "node:fs";
import path from "node:path";

const { readPlan } = await import("../lib/plan.ts");
const { PACK, ROOT, writePack } = await import("../lib/repo.ts");
const { FILES, make, packed } = await import("../lib/search/index.ts");
const { packMeaning } = await import("../lib/search/pack-meaning.ts");

rmSync(PACK, { recursive: true, force: true });
const { atoms, bytes } = writePack();
const { packedReadings, READINGS } = await import("../lib/developments.ts");
const { DRILLS, packedDrills } = await import("../lib/drills.ts");
writeFileSync(path.join(PACK, READINGS), JSON.stringify(packedReadings()));
writeFileSync(path.join(PACK, DRILLS), JSON.stringify(packedDrills()));
const plan = JSON.stringify(readPlan(ROOT));
writeFileSync(path.join(PACK, "plan.json"), plan);
const { countFacts, WELCOME } = await import("../lib/welcome.ts");
const facts = countFacts();
writeFileSync(WELCOME, JSON.stringify(facts));
console.log(`${facts.certified} of ${facts.proofs} proofs have a certificate; ${facts.readings} readings in ${facts.subjects} subjects`);
const index = make();
let size = 0;
for (const [part, data] of Object.entries(packed(index))) {
  writeFileSync(FILES[part], data);
  size += data.length;
}
console.log(`${atoms} atoms packed, ${(bytes / 1e6).toFixed(1)} MB; the plan, ${(plan.length / 1e6).toFixed(1)} MB; the index of ${index.docs.length} pages, ${(size / 1e6).toFixed(1)} MB`);
try {
  // Vercel keeps .next/cache from one build to the next, so only new texts are read by the model.
  const { all, fresh } = await packMeaning(index.docs, path.join(import.meta.dirname, "..", ".next", "cache", "meaning"));
  console.log(`search by meaning: ${all} texts, ${fresh} of them new or changed`);
} catch (e) {
  console.warn(`WARNING: the search will go by words and formulas alone, because the model for meaning could not be had. ${e}`);
}
const { packLean } = await import("../lib/lean-pack.ts");
const lean = packLean();
console.log(`${lean.statements} formal statements packed, ${(lean.bytes / 1e6).toFixed(1)} MB; ${lean.missing} were not found in their files`);
const { catalogue } = await import("../app/way/catalogue.js");
writeFileSync("public/way-data.json", JSON.stringify(catalogue()));
const { writeFaces } = await import("./faces.mjs");
console.log(writeFaces());
