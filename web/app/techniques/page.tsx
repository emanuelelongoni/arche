import type { Metadata } from "next";
import Link from "next/link";
import { AtomRows } from "../../components/Atom";
import { Header } from "../../components/Mark";
import { labelHtml } from "../../lib/render";
import { familyIds, incoming, loadAtom, readText } from "../../lib/repo";
import { cueOf, gistOf, shared, situations } from "../../lib/techniques";

export const metadata: Metadata = { title: "Techniques" };

const FAMILY: Record<string, string> = { basics: "First moves", "p-groups": "Groups of prime power order", sylow: "Sylow subgroups", inquiry: "Asking further", "fixed-points": "Fixed points", "free-groups": "Free groups", "matrix-groups": "Matrix groups", "quotients-and-induction": "Quotients and induction" };
const familyName = (key: string) => FAMILY[key] ?? key[0].toUpperCase() + key.slice(1);

/** The techniques of group theory, in the families of the catalogue. */
function families(): { title: string; ids: string[] }[] {
  const of = (JSON.parse(readText("library/clusters", "techniques.json")) as { families: Record<string, string[]> }).families;
  const placed = new Set(shared());
  const out: { title: string; ids: string[] }[] = [];
  for (const [key, ids] of Object.entries(of)) {
    const l = ids.filter((id) => !placed.has(id));
    l.forEach((id) => placed.add(id));
    if (l.length) out.push({ title: familyName(key), ids: l });
  }
  const rest = (familyIds().get("techniques") ?? []).filter((id) => !placed.has(id) && loadAtom(id)?.kind === "technique");
  if (rest.length) out.push({ title: "Others", ids: rest });
  return out;
}

/** The techniques, by what somebody wants to do and what they see. */
export default function TechniquesPage() {
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/library">All subjects</Link>
        </nav>
      </Header>
      <main className="page page--techniques">
        <header className="page__head">
          <h1 className="t-h1">Techniques</h1>
          <p>A technique is an argument that one can recognise and carry out, in places that have little else in common. Each is listed here by what one sees before one knows how the proof goes.</p>
          <p>
            <Link href="/techniques/practice">Practise seeing them</Link>
          </p>
          <p className="draft">These texts are drafts.</p>
        </header>
        <nav className="subjects" aria-label="What is wanted">
          {situations().map((s) => (
            <a key={s.id} href={`#${s.id}`}>
              {s.title}
            </a>
          ))}
        </nav>
        {situations().map((s) => (
          <section key={s.id} id={s.id} className="situation">
            <h2 className="t-h2">{s.title}</h2>
            <p>{s.about}</p>
            <ul className="cues">
              {s.techniques.map((id) => (
                <li key={id}>
                  <p dangerouslySetInnerHTML={{ __html: cueOf(id) }} />
                  <div>
                    <Link href={`/atom/${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(id) }} />
                    <small dangerouslySetInnerHTML={{ __html: gistOf(id) }} />
                  </div>
                </li>
              ))}
            </ul>
          </section>
        ))}
        <section id="groups" className="situation">
          <h2 className="t-h2">For groups</h2>
          <p>Narrower ones, which the library has collected from proofs about groups.</p>
          {families().map((f) => (
            <details key={f.title} className="more">
              <summary>{f.title}</summary>
              <AtomRows ids={[...f.ids].sort((a, b) => incoming(b).atWork.length - incoming(a).atWork.length)} gist={gistOf} />
            </details>
          ))}
        </section>
      </main>
    </>
  );
}
