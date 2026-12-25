import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { subjects } from "../../lib/subjects";

export const metadata: Metadata = { title: "All subjects" };

/** Everything in the library, by subject and family. */
export default function LibraryPage() {
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/map">The map</Link>
        </nav>
      </Header>
      <main className="page page--subjects">
        <header className="page__head">
          <h1 className="t-h1">All subjects</h1>
          <p className="draft">These texts are drafts.</p>
        </header>
        <nav className="subjects" aria-label="Subjects">
          {subjects().map((s) => (
            <a key={s.key} href={`#${s.key}`}>
              {s.title}
            </a>
          ))}
        </nav>
        {subjects().map((s) => (
          <section key={s.key} id={s.key} className="subject">
            <h2 className="t-h2">{s.key === "techniques" ? <Link href="/techniques">{s.title}</Link> : s.title}</h2>
            {s.key === "techniques" && (
              <p>
                <Link href="/techniques">By what one wants to do</Link>, and <Link href="/techniques/practice">practice in seeing them</Link>
              </p>
            )}
            <ul>
              {s.families.map((f) => (
                <li key={f.name}>
                  <Link href={`/family/${f.name}`} prefetch={false}>
                    {f.title}
                  </Link>
                </li>
              ))}
            </ul>
          </section>
        ))}
      </main>
    </>
  );
}
