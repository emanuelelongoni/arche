import { developments } from "../../../lib/developments";
import { gathered, inquiries } from "../../../lib/inquiries";
import { plainText } from "../../../lib/render";
import { kindName, titled } from "../../../lib/repo";

const fold = (s: string) => s.toLowerCase().normalize("NFD").replace(/\p{M}/gu, "");

/** Places by name: readings first, then inquiries, then atoms that have a title. */
export function GET(request: Request) {
  const words = fold(new URL(request.url).searchParams.get("q") ?? "").split(/\s+/).filter(Boolean);
  const fits = (title: string) => {
    const t = fold(title);
    return words.every((w) => t.includes(w));
  };
  const readings = [...developments().values()].map((d) => ({ href: `/read/${d.id}`, title: plainText(d.title), kind: "Reading" }));
  const plans = [...gathered().values()].map((d) => ({ href: `/read/${d.id}`, title: plainText(d.title), kind: "Reading to come" }));
  const wider = inquiries().map((q) => ({ href: `/inquiry/${q.name}`, title: q.title, kind: "Inquiry" }));
  const near = [...readings, ...plans, ...wider].filter((p) => fits(p.title));
  if (!words.length) return Response.json(near.slice(0, 8));
  const atoms = titled()
    .filter((a) => fits(a.title))
    .sort((a, b) => a.title.length - b.title.length)
    .slice(0, 14)
    .map((a) => ({ href: `/atom/${a.id}`, title: plainText(a.title), kind: kindName(a.kind) }));
  return Response.json([...near.slice(0, 6), ...atoms].slice(0, 16));
}
