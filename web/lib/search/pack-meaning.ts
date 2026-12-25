// What `npm run build` does for the search by meaning. The server only reads what this leaves.
import { createHash } from "node:crypto";
import { copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { PACK } from "../repo";
import type { Doc } from "./index";
import { hasPoint, load, LONG, markOf, MODEL, MOST, OF, POINTS, textOf } from "./meaning";

const SOURCE = "https://huggingface.co/Xenova/all-MiniLM-L6-v2/resolve/751bff37182d3f1213fa05d7196b954e230abad9";
const PARTS = [
  { from: "onnx/model_quantized.onnx", as: MODEL.program, sum: "afdb6f1a0e45b715d0bb9b11772f032c399babd23bfc31fed1c170afc848bdb1" },
  { from: "tokenizer.json", as: MODEL.words, sum: "da0e79933b9ed51798a3ae27893d3c5fa4a201126cef75586296df9b4d2c62a0" },
];

/** A point in one byte for each number, made as large as they allow. */
const small = (p: Float32Array): Int8Array => {
  const top = p.reduce((m, v) => Math.max(m, Math.abs(v)), 1e-9);
  return Int8Array.from(p, (v) => Math.round((127 * v) / top));
};

/** Fetches the model once into `kept`, and puts it and the points of all pages into the pack. A text that has not changed keeps its point from the last build. */
export async function packMeaning(docs: Doc[], kept: string): Promise<{ all: number; fresh: number }> {
  mkdirSync(kept, { recursive: true });
  for (const { from, as, sum } of PARTS) {
    const at = path.join(kept, as);
    const right = (b: Buffer) => createHash("sha256").update(b).digest("hex") === sum;
    if (!existsSync(at) || !right(readFileSync(at))) {
      const answer = await fetch(`${SOURCE}/${from}`, { signal: AbortSignal.timeout(60_000) });
      if (!answer.ok) throw new Error(`${from}: ${answer.status}`);
      const file = Buffer.from(await answer.arrayBuffer());
      if (!right(file)) throw new Error(`${from} is not the file that was chosen`);
      writeFileSync(at, file);
    }
  }
  const [keysAt, pointsAt] = [path.join(kept, "keys.json"), path.join(kept, "points.bin")];
  const old = new Map<string, Int8Array>();
  if (existsSync(keysAt) && existsSync(pointsAt)) {
    const file = readFileSync(pointsAt);
    (JSON.parse(readFileSync(keysAt, "utf8")) as string[]).forEach((k, i) => old.set(k, new Int8Array(file.buffer, file.byteOffset + i * LONG, LONG)));
  }
  const texts = docs.filter(hasPoint).map(textOf);
  const keys = texts.map((t) => createHash("sha256").update(`${PARTS[0].sum} ${MOST} ${t}`).digest("base64url").slice(0, 16));
  // Texts of one length together, so that little of a row is empty.
  const fresh = keys.flatMap((k, i) => (old.has(k) ? [] : [i])).sort((a, b) => texts[a].length - texts[b].length);
  if (fresh.length) {
    const model = await load(kept, 0);
    for (let i = 0; i < fresh.length; i += 32) {
      const some = fresh.slice(i, i + 32);
      (await model.points(some.map((j) => texts[j]))).forEach((p, j) => old.set(keys[some[j]], small(p)));
    }
  }
  const points = Buffer.alloc(keys.length * LONG);
  keys.forEach((k, i) => points.set(new Uint8Array(old.get(k)!.slice().buffer), i * LONG));
  writeFileSync(keysAt, JSON.stringify(keys));
  writeFileSync(pointsAt, points);
  writeFileSync(POINTS, points);
  writeFileSync(OF, markOf(texts));
  for (const { as } of PARTS) copyFileSync(path.join(kept, as), path.join(PACK, as));
  return { all: keys.length, fresh: fresh.length };
}
