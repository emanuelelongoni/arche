import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { inquiry, plan } from "../../lib/inquiries";
import { inline } from "../../lib/render";

export const metadata: Metadata = { title: "The whole plan" };

function To({ name }: { name: string }) {
  return <Link href={`/inquiry/${name}`} prefetch={false} dangerouslySetInnerHTML={{ __html: inline(inquiry(name)!.question) }} />;
}

/** Everything above the readings: the trees, the arcs that go through several of them, and the seven questions. */
export default function PlanPage() {
  const { trees, arcs, turns } = plan();
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/">Back to the crown</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 40 }}>
          <h1 className="t-h1">The whole plan</h1>
          <p className="draft">A draft. Most of these questions are outlines, and wait for their readings.</p>
        </header>
        <section className="links">
          <h2>Subjects</h2>
          <ul className="rows">
            {trees.map((t) => (
              <li key={t.id}>
                <Link href={`/plan/${t.id}`} className="next" prefetch={false}>
                  {t.title}
                </Link>
                <p className="why" dangerouslySetInnerHTML={{ __html: inline(t.shape) }} />
              </li>
            ))}
          </ul>
        </section>
        <section className="links">
          <h2>One idea through several subjects</h2>
          {arcs.map((a) => (
            <details key={a.id} id={a.id}>
              <summary dangerouslySetInnerHTML={{ __html: inline(a.title) }} />
              <p dangerouslySetInnerHTML={{ __html: inline(a.idea) }} />
              <ol>
                {a.steps.map(([name, what]) => (
                  <li key={name}>
                    <To name={name} />
                    <p className="why" dangerouslySetInnerHTML={{ __html: inline(what) }} />
                  </li>
                ))}
              </ol>
            </details>
          ))}
        </section>
        <section className="links">
          <h2>Seven questions to ask of everything</h2>
          {turns.map((u) => (
            <details key={u.id} id={u.id}>
              <summary dangerouslySetInnerHTML={{ __html: inline(u.question) }} />
              <ul>
                {[u.root, ...u.through].map((name) => (
                  <li key={name}>
                    <To name={name} />
                  </li>
                ))}
              </ul>
            </details>
          ))}
        </section>
      </main>
    </>
  );
}
