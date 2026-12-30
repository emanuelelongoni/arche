// Offline preview. There is no trusted erasure authority yet. See ../RECOVERY.md.
import { closeSync, constants, fstatSync, openSync, readSync } from "node:fs";
import { PACKED } from "./nightly-copy.ts";
import { prepareRecovery } from "./recovery.ts";

function read(file) {
  const fd = openSync(file, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const stat = fstatSync(fd);
    if (!stat.isFile() || stat.size > PACKED) throw new Error();
    const bytes = Buffer.alloc(stat.size + 1);
    if (readSync(fd, bytes) !== stat.size) throw new Error();
    return bytes.subarray(0, stat.size);
  } finally {
    closeSync(fd);
  }
}

const [file, flag, ...rest] = process.argv.slice(2);
let refusal = "Expected a nightly file and optionally --write. See RECOVERY.md.";
try {
  if (!file || file.startsWith("-") || (flag !== undefined && flag !== "--write") || rest.length) throw new Error();
  refusal = "Cannot read a complete, valid nightly copy within the offline limits.";
  const plan = await prepareRecovery(read(file));
  console.log(JSON.stringify(plan.summary));
  if (flag === "--write") {
    refusal = "Write refused. No independent recovery authority is configured. See RECOVERY.md.";
    await plan.apply();
  }
} catch {
  console.error(refusal);
  process.exitCode = 1;
}
