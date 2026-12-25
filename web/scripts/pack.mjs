// Puts the atoms, the plan and the index of the connector into web/.pack, for a server that has no library beside it.
// See lib/repo.ts, lib/inquiries.ts and lib/mcp/look.ts.
import "./hooks.mjs";
import { writeFileSync } from "node:fs";
import path from "node:path";

const { readPlan } = await import("../lib/plan.ts");
const { PACK, ROOT, writePack } = await import("../lib/repo.ts");
const { LOOK, packed } = await import("../lib/mcp/look.ts");

const { atoms, bytes } = writePack();
const plan = JSON.stringify(readPlan(ROOT));
writeFileSync(path.join(PACK, "plan.json"), plan);
const look = packed();
writeFileSync(LOOK, look);
console.log(`${atoms} atoms packed, ${(bytes / 1e6).toFixed(1)} MB; the plan, ${(plan.length / 1e6).toFixed(1)} MB; the index, ${(look.length / 1e6).toFixed(1)} MB`);
