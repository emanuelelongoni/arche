// Search by meaning: a small language model turns a question, and what each page says, into a point each, and
// points near each other mean something similar, whatever their words. The model (all-MiniLM-L6-v2, Apache 2.0, 23 MB) runs in the
// server itself: no question goes to a service, and none costs anything. Without the model or its points, the
// search goes by words and formulas alone.
import { begin, failure } from "../diagnostics/probe";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import type { InferenceSession } from "onnxruntime-node";
import { PACK } from "../repo";
import type { Doc } from "./index";

/** The files of the model, as they lie in the pack. */
export const MODEL = { program: "meaning.onnx", words: "meaning-words.json" };
export const POINTS = path.join(PACK, "meaning.bin");
/** Says which texts the points were made of, so that they are never taken for those of other pages. */
export const OF = path.join(PACK, "meaning.txt");
export const markOf = (texts: string[]) => createHash("sha256").update(texts.join("\n")).digest("hex");
/** How many numbers make a point. */
export const LONG = 384;
/** Pieces of words that the model reads of a text. */
export const MOST = 96;

/** Proofs and witnesses are found by their words. What they are about is said by what they belong to. */
export const hasPoint = (d: Doc) => !["proof", "witness"].includes(d.kind);
export const textOf = (d: Doc) => `${d.plain}. ${d.says.replace(/[$\\*]/g, "")}`;

/** Cuts a text into the pieces that the model knows, as its authors do: small letters without accents, single signs, the longest known piece first. */
export function cut(text: string, known: Map<string, number>): number[] {
  const out: number[] = [];
  const parts = text.toLowerCase().normalize("NFD").replace(/\p{Mn}/gu, "").match(/[\p{P}$+<=>^`|~]|[^\s\p{P}$+<=>^`|~]+/gu) ?? [];
  for (const part of parts) {
    const mine: number[] = [];
    for (let from = 0; from < part.length; ) {
      let to = part.length;
      let id: number | undefined;
      while (to > from && (id = known.get((from ? "##" : "") + part.slice(from, to))) === undefined) to--;
      if (id === undefined) {
        mine.splice(0, mine.length, known.get("[UNK]")!);
        break;
      }
      mine.push(id);
      from = to;
    }
    out.push(...mine);
    if (out.length >= MOST - 2) break;
  }
  return [known.get("[CLS]")!, ...out.slice(0, MOST - 2), known.get("[SEP]")!];
}

interface Model {
  points: (texts: string[]) => Promise<Float32Array[]>;
}
export async function load(folder: string, threads: number): Promise<Model> {
  // The local stdio SDK starts a child with a filtered environment. Opt out before native initialisation.
  if (!process.env.VERCEL) process.env.ORT_DISABLE_TELEMETRY = "1";
  const { InferenceSession, Tensor } = await import("onnxruntime-node");
  const known = new Map(Object.entries((JSON.parse(readFileSync(path.join(/*turbopackIgnore: true*/ folder, MODEL.words), "utf8")) as { model: { vocab: Record<string, number> } }).model.vocab));
  const session: InferenceSession = await InferenceSession.create(path.join(/*turbopackIgnore: true*/ folder, MODEL.program), { intraOpNumThreads: threads, interOpNumThreads: 1 });
  return {
    async points(texts) {
      const rows = texts.map((t) => cut(t, known));
      const n = Math.max(...rows.map((r) => r.length));
      const ids = new BigInt64Array(rows.length * n);
      const there = new BigInt64Array(rows.length * n);
      rows.forEach((r, i) => r.forEach((id, j) => ((ids[i * n + j] = BigInt(id)), (there[i * n + j] = 1n))));
      const of = (data: BigInt64Array) => new Tensor("int64", data, [rows.length, n]);
      const out = (await session.run({ input_ids: of(ids), attention_mask: of(there), token_type_ids: of(new BigInt64Array(ids.length)) })).last_hidden_state.data as Float32Array;
      return rows.map((r, i) => {
        // The point of a text is the mean of those of its pieces.
        const p = new Float32Array(LONG);
        for (let j = 0; j < r.length; j++) for (let k = 0; k < LONG; k++) p[k] += out[(i * n + j) * LONG + k];
        const size = Math.hypot(...p) || 1;
        return p.map((v) => v / size);
      });
    },
  };
}

interface Ready {
  model: Model;
  points: Int8Array;
  size: Float32Array;
}
const g = globalThis as typeof globalThis & { __archeMeaning?: Promise<Ready | null> };
function ready(docs: Doc[]): Promise<Ready | null> {
  if (g.__archeMeaning) return g.__archeMeaning;
  const end = begin("model");
  return (g.__archeMeaning = (async () => {
    if (!existsSync(POINTS)) return null;
    const file = readFileSync(POINTS);
    const points = new Int8Array(file.buffer, file.byteOffset, file.length);
    if (readFileSync(OF, "utf8") !== markOf(docs.filter(hasPoint).map(textOf))) return null;
    const size = new Float32Array(points.length / LONG);
    for (let i = 0; i < size.length; i++) {
      let s = 0;
      for (let k = i * LONG; k < (i + 1) * LONG; k++) s += points[k] * points[k];
      size[i] = Math.sqrt(s) || 1;
    }
    return { model: await load(PACK, 1), points, size };
  })().then(
    (loaded) => { end?.(loaded ? "ok" : "fallback"); return loaded; },
    (e) => { end?.(failure(e)); console.error("Search by meaning is off:", e); return null; },
  ));
}

/** How near each page is to a question, from -1 to 1, in the order of the pages. Null where there is no model. */
export async function nearness(asked: string, docs: Doc[]): Promise<Float32Array | null> {
  const r = await ready(docs);
  if (!r) return null;
  const [q] = await r.model.points([asked]);
  const out = new Float32Array(docs.length).fill(-1);
  let n = 0;
  docs.forEach((d, i) => {
    if (!hasPoint(d)) return;
    let s = 0;
    for (let k = 0, at = n * LONG; k < LONG; k++, at++) s += q[k] * r.points[at];
    out[i] = s / r.size[n++];
  });
  return out;
}
