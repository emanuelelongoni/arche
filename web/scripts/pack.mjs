// Puts the atoms into web/.pack, for a server that has no library beside it. See lib/repo.ts.
import { writePack } from "../lib/repo.ts";

const { atoms, bytes } = writePack();
console.log(`${atoms} atoms packed, ${(bytes / 1e6).toFixed(1)} MB`);
