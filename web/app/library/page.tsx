import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { LibraryReference } from "../../components/study/Reference";
import { subjects } from "../../lib/subjects";
import { listed } from "../../lib/subjectKeys";

export const metadata: Metadata = { title: "Reference" };

export default function LibraryPage() {
  return (
    <>
      <Header />
      <main className="page library">
        <LibraryReference>
          <h1 className="t-h1">Reference</h1>
          <nav className="reference-index" aria-label="Reference by subject">
            {subjects().filter((s) => listed(s.key)).map((s) => (
              <details key={s.key} data-subject={s.key}>
                <summary>{s.title}</summary>
                <ul>
                  {s.families.map((f) => <li key={f.name}><a href={`/family/${f.name}`}>{f.title}</a></li>)}
                </ul>
              </details>
            ))}
          </nav>
        </LibraryReference>
        <nav className="reference-also" aria-label="Across the subjects">
          <Link href="/techniques">Techniques, by what one sees</Link>
          <Link href="/false">False claims, by the theorem they come from</Link>
        </nav>
        <p className="draft">These texts are drafts.</p>
      </main>
    </>
  );
}
