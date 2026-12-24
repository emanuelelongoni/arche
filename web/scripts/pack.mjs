// Puts the atoms and the plan into web/.pack, for a server that has no library beside it. See lib/repo.ts and lib/inquiries.ts.
import { writeFileSync } from "node:fs";
import path from "node:path";
import { readPlan } from "../lib/plan.ts";
import { PACK, ROOT, writePack } from "../lib/repo.ts";

const { atoms, bytes } = writePack();
const plan = JSON.stringify(readPlan(ROOT));
writeFileSync(path.join(PACK, "plan.json"), plan);
console.log(`${atoms} atoms packed, ${(bytes / 1e6).toFixed(1)} MB; the plan, ${(plan.length / 1e6).toFixed(1)} MB`);
