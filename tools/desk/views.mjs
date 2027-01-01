// Both branches renamed subjectOf independently. Git groups that change with the
// preceding import, so -X theirs can discard the import of home while accepting
// the deletion of its local definition. Factor out the shared rename first.
import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";

const [base, ours, theirs] = process.argv.slice(2);
const renamed = 'import { familyTitle, subjectOfFamily } from "../subjects";';
if ([ours, theirs].every((file) => readFileSync(file, "utf8").includes(renamed))) {
  writeFileSync(base, readFileSync(base, "utf8").replace('import { familyTitle, subjectOf } from "../subjects";', renamed));
}
execFileSync("git", ["merge-file", "--theirs", ours, base, theirs]);
