import { developments } from "../../../lib/developments";
import { gathered, inquiries } from "../../../lib/inquiries";
import { plainText } from "../../../lib/render";
import { kindName, titled } from "../../../lib/repo";

const fold = (s: string) => s.toLowerCase().normalize("NFD").replace(/\p{M}/gu, "");

/** How well a name answers: it is what was asked, begins with it, has it at the start of a word, or has it somewhere. */
const rank = (title: string, asked: string) => {
  const t = fold(title);
  return t === asked ? 0 : t.startsWith(asked) ? 1 : ` ${t.replace(/[^\p{L}\p{N}]+/gu, " ")}`.includes(` ${asked}`) ? 2 : 3;
};

/** Places by name: readings first, then inquiries, then atoms that have a title. `n` asks for more than the usual sixteen. */
export function GET(request: Request) {
  const asked = new URL(request.url).searchParams;
  const words = fold(asked.get("q") ?? "").split(/\s+/).filter(Boolean);
  const most = Math.min(Math.max(Math.trunc(Number(asked.get("n"))) || 16, 1), 60);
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
    .map((a) => ({ ...a, rank: rank(a.title, words.join(" ")) }))
    .sort((a, b) => a.rank - b.rank || a.title.length - b.title.length)
    .slice(0, most)
    .map((a) => ({ href: `/atom/${a.id}`, title: plainText(a.title), kind: kindName(a.kind) }));
  return Response.json([...near.slice(0, 6), ...atoms].slice(0, most));
}
