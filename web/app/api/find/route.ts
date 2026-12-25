import { developments } from "../../../lib/developments";
import { inline, plainText } from "../../../lib/render";
import { kindName } from "../../../lib/repo";
import { type Found, KINDS } from "../../../lib/search/kinds";
import { answer } from "../../../lib/search/search";

const html = (md: string) => inline(md).replace(/<\/?a\b[^>]*>/g, "");

/**
 * What answers to `q`, the best first: names with their mathematics as HTML, from the library's own text and never from
 * the question. `n` is how many, `kind` one of KINDS. Without a question, the first readings.
 */
export async function GET(request: Request) {
  const asked = new URL(request.url).searchParams;
  const q = (asked.get("q") ?? "").slice(0, 300);
  const most = Math.min(Math.max(Math.trunc(Number(asked.get("n"))) || 16, 1), 40);
  if (!q.trim()) {
    const places = [...developments().values()].slice(0, 8).map((d) => ({ href: `/read/${d.id}`, title: plainText(d.title), name: html(d.title), kind: "Reading", says: "", where: "" }));
    return Response.json({ places, instead: [] } satisfies Found);
  }
  const { hits, instead } = await answer(q, { most, typing: true, kinds: KINDS.find((k) => k.key === asked.get("kind"))?.kinds });
  return Response.json({ places: hits.map(({ doc: d }) => ({ href: d.href, title: d.plain, name: html(d.name), kind: kindName(d.kind), says: html(d.says), where: d.where })), instead } satisfies Found);
}
