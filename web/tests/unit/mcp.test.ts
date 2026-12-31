// The connector as an assistant meets it: started as a program and asked over the protocol.
import { strict as assert } from "node:assert";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, before, test } from "node:test";
import { Client } from "@modelcontextprotocol/client";
import { StdioClientTransport } from "@modelcontextprotocol/client/stdio";
import { fromFile, toFile } from "../../lib/study/backup.ts";
import type { Paper } from "../../lib/study/store.ts";

const script = path.join(import.meta.dirname, "..", "..", "scripts", "mcp.mjs");
const folder = mkdtempSync(path.join(tmpdir(), "arche-mcp-"));
const copy = path.join(folder, "copy.json");
const at = Date.UTC(2026, 11, 20);
const paper = (id: string, title: string, rest: Partial<Paper>): Paper => ({ v: 1, id, title, strokes: [], things: [], made: at, changed: at, ...rest });
const answered = { drill: "grp.cosets.lagrange/below-six", result: "wrong", given: null, at };
writeFileSync(
  copy,
  toFile([
    paper("answer:grp.cosets.lagrange/below-six", "Below six", { answer: { source: "Every group with 4 elements is cyclic.", hand: null } }),
    paper("done:log-2026-12", "Exercises", { things: [{ id: "a", at: "", x: 0, y: 0, type: "object", name: "answer", state: answered }] }),
  ]),
);

const start = async (...more: string[]) => {
  const client = new Client({ name: "test", version: "0" });
  await client.connect(new StdioClientTransport({ command: process.execPath, args: [script, ...more], stderr: "ignore" }));
  return client;
};
let open: Client;
let mine: Client;
before(async () => {
  [open, mine] = await Promise.all([start(), start("--copy", copy)]);
});
after(() => Promise.all([open.close(), mine.close()]));
const ask = async (c: Client, name: string, args: Record<string, unknown> = {}) => {
  const r = await c.callTool({ name, arguments: args });
  return { failed: !!r.isError, text: (r.content as { text: string }[]).map((x) => x.text).join("") };
};

test("without a copy there are no tools about a reader", async () => {
  const names = (await open.listTools()).tools.map((t) => t.name);
  assert.deepEqual(names, ["find", "read", "connections", "answer_key"]);
  const all = (await mine.listTools()).tools;
  assert.deepEqual(all.map((t) => t.name).slice(4), ["my_study", "keep_note"]);
  assert.deepEqual(all.filter((t) => !t.annotations?.readOnlyHint).map((t) => t.name), ["keep_note"]);
});

test("finds by what an atom says", async () => {
  assert.match((await ask(open, "find", { query: "Lagrange's theorem order of a subgroup divides", most: 5 })).text, /\(grp\.cosets\.lagrange\)/);
  assert.match((await ask(open, "find", { query: "count orbits", kind: "reading" })).text, /dev\.grp\.actions\.burnside\.counting-orbits/);
  assert.match((await ask(open, "find", { query: "zzzzqqq" })).text, /^Nothing in the library/);
});

test("an exercise is given without its answer, and the key with it", async () => {
  const key = (await ask(open, "answer_key", { exercise: "grp.cosets.lagrange/below-six" })).text;
  assert.match(key, /What any correct answer must establish/);
  const problem = (await ask(open, "find", { query: "coset", kind: "problem", most: 30 })).text.match(/\((\S+?)\) https/)![1];
  const text = (await ask(open, "read", { id: problem })).text;
  assert.match(text, /solution/);
  assert.doesNotMatch(text, /One good answer/);
  assert.match((await ask(open, "read", { id: "x.grp.cosets.lagrange.01.solution" })).text, /^This is the solution of/);
});

test("a reading is told in words, and says where its answers are", async () => {
  const id = "dev.grp.cosets.product-formula.size";
  const text = (await ask(open, "read", { id })).text;
  assert.doesNotMatch(text, /^:::?\w|^\+\+\+|\[\^|!\[[^\]]*\](?!\()/m);
  assert.match(text, /QUESTION TO STOP AT/);
  assert.match(text, /Note in the margin, at “/);
  // Every exercise is named, and what stands behind the name can be fetched.
  const named = [...text.matchAll(/call answer_key with (\S+?)\.(?=\s|\))/g)].map((m) => m[1]);
  assert.ok(named.includes(`${id}#all-products`) && named.some((n) => n.startsWith(`${id}/`)), String(named));
  for (const exercise of new Set(named)) {
    const key = await ask(open, "answer_key", { exercise });
    assert.ok(!key.failed && /Answer|answer|right order|blanks/.test(key.text), exercise);
  }
});

test("no answer to a written exercise stands in the reading", async () => {
  const id = "dev.grp.cosets.product-formula.size";
  const text = (await ask(open, "read", { id })).text.replace(/\s+/g, " ");
  const written = [...text.matchAll(/EXERCISE (\S+), to be/g)].map((m) => m[1]);
  assert.ok(written.length);
  for (const exercise of written) {
    const answer = (await ask(open, "answer_key", { exercise })).text.split("Any other correct route is as good.\n")[1]?.split("\n\nWhat any")[0].replace(/\s+/g, " ").trim();
    if (answer) assert.ok(!text.includes(answer.slice(0, 80)), exercise);
  }
});

test("what is not there is said, also for names that lead out of the library", async () => {
  for (const id of ["no.such.atom", "../../package", ""]) for (const [tool, key] of [["read", "id"], ["connections", "id"], ["answer_key", "exercise"]]) assert.ok((await ask(open, tool, { [key]: id })).failed, `${tool} ${id}`);
});

test("sees the study, and a note only adds", async () => {
  const before = readFileSync(copy, "utf8");
  const text = (await ask(mine, "my_study")).text;
  assert.match(text, /Every group with 4 elements is cyclic/);
  assert.match(text, /wrong answer[^\n]*\n- grp\.cosets\.lagrange\/below-six/);
  for (const title of ["First", "Second"]) await ask(mine, "keep_note", { title, text: "Why is $H$ normal here?" });
  assert.equal(readFileSync(copy, "utf8"), before);
  const read = fromFile(readFileSync(path.join(folder, "arche-notes.json"), "utf8"));
  assert.ok("papers" in read && read.lost === 0);
  assert.deepEqual(read.papers.map((p) => p.title), ["First", "Second"]);
  assert.match((await ask(mine, "my_study")).text, /Second/);
});
