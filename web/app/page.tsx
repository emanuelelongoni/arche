import Link from "next/link";
import { MemberLink } from "../components/Members";
import { Plant } from "../components/Plant";
import { designed, inOrder, trees } from "../lib/inquiries";
import { plantData } from "../lib/plant/data";
import { plainText } from "../lib/render";

export default function Home() {
  const data = plantData();
  return (
    <main>
      <h1 className="sr">Archē, an open mathematical library</h1>
      <Plant data={data}>
        {trees().map((t, i) => (
          <section key={t.id} className="listing__tree">
            <h2 className="t-h1">{t.title}</h2>
            <p className="quiet">The texts are drafts.</p>
            {data.trees[i].chapters && (
              <p>
                <Link href={data.trees[i].chapters.href}>{data.trees[i].chapters.label}</Link>
              </p>
            )}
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
          <p className="quiet">The whole library, with what stands on no tree yet.</p>
        </section>
      </Plant>
    </main>
  );
}
