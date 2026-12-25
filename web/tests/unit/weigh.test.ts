import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, openSync, closeSync, rmSync, ftruncateSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

/** A build with one function that takes along one file of so many megabytes (empty inside, so it needs no room). */
function build(megabytes: number) {
  const at = mkdtempSync(path.join(tmpdir(), "weigh-"));
  const route = path.join(at, "server", "app", "mcp");
  mkdirSync(route, { recursive: true });
  const file = openSync(path.join(at, "search.bin"), "w");
  ftruncateSync(file, megabytes * 1e6);
  closeSync(file);
  writeFileSync(path.join(route, "route.js.nft.json"), JSON.stringify({ files: ["../../../search.bin", "../../../search.bin", "../../../gone"] }));
  const { GITHUB_ACTIONS: _, ...env } = process.env;
  const out = spawnSync(process.execPath, ["scripts/weigh.mjs", at], { encoding: "utf8", env });
  rmSync(at, { recursive: true });
  return out;
}

test("warns when a function nears what Vercel allows, and never stops the build", () => {
  const small = build(199);
  assert.equal(small.status, 0);
  assert.match(small.stdout, /\/mcp, has 199 MB of the 250/);
  assert.equal(small.stderr, "");
  const large = build(201);
  assert.equal(large.status, 0);
  assert.match(large.stderr, /^Warning: \/mcp has 201 MB.*search\.bin 201/);
});
