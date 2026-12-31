import { developments } from "../../../lib/developments";
import { inline, plainText } from "../../../lib/render";
import { kindName } from "../../../lib/repo";
import { FROM } from "../../../lib/search/index";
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
  return Response.json({ places: hits.map(({ doc: d }) => ({ href: d.href, title: d.lead ? `${d.lead} ${d.plain}` : d.plain, name: html(d.name), kind: kindName(d.kind), says: html(d.says), where: d.where, lead: d.lead, ...(d.claim && { claim: html(d.claim), before: d.cut ? FROM : "Not true:" }) })), instead } satisfies Found);
}

/** Somebody is about to ask: have the index and the model at hand by then. As a POST, so that no cache answers for the server. */
export async function POST() {
  await answer("a first question");
  return new Response(null, { status: 204 });
}
