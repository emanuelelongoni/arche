import type { Metadata } from "next";
import Link from "next/link";
import { Crown } from "../../components/Crown";
import { MemberLink } from "../../components/Members";
import { designed, inOrder, trees } from "../../lib/inquiries";
import { crownData } from "../../lib/crown/data";
import { plainText } from "../../lib/render";

export const metadata: Metadata = { title: "The map" };

/** All of mathematics in the plan, as one crown. */
export default function MapPage() {
  const data = crownData();
  return (
    <main>
      <h1 className="sr">The map of the library</h1>
      <Crown data={data}>
        {trees().map((t) => (
          <section key={t.id} className="listing__tree">
            <h2 className="t-h1">{t.title}</h2>
            <p className="quiet">The texts are drafts.</p>
            <p>
              <Link href={`/plan/${t.id}`} prefetch={false}>
                All of {t.title.toLowerCase()}
              </Link>
            </p>
            {designed()
              .filter((q) => q.tree === t.id)
              .map((q) => (
                <article key={q.name}>
                  <h3 className="t-h2">
                    <Link href={`/inquiry/${q.name}`} prefetch={false}>
                      {q.title}
                    </Link>
                  </h3>
                  <p className="quiet">{plainText(q.question)}</p>
                  <ol>
                    {inOrder(q).map((m) => (
                      <li key={m.handle} data-role={m.role}>
                        <MemberLink m={m} />
                        {m.role !== "spine" && <span className="tag">{m.role}</span>}
                      </li>
                    ))}
                  </ol>
                </article>
              ))}
          </section>
        ))}
        <section className="listing__tree">
          <h2 className="t-h1">
            <Link href="/plan" prefetch={false}>
              The whole plan
            </Link>
          </h2>
          <p className="quiet">Every subject with its questions, most of them still outlines.</p>
        </section>
        <section className="listing__tree">
          <h2 className="t-h1">
            <Link href="/library" prefetch={false}>
              All subjects
            </Link>
          </h2>
          <p className="quiet">The whole library, with what stands in no reading yet.</p>
        </section>
        <section className="listing__tree">
          <h2 className="t-h1">
            <Link href="/techniques" prefetch={false}>
              Techniques
            </Link>
          </h2>
          <p className="quiet">The arguments that come back in every subject, by what one sees before one knows the proof.</p>
        </section>
      </Crown>
    </main>
  );
}
