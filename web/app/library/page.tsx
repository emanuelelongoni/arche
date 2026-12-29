import type { Metadata } from "next";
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
        <p className="draft">These texts are drafts.</p>
      </main>
    </>
  );
}
