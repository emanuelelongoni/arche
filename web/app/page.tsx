import Link from "next/link";
import { Joined, MemberLink } from "../components/Members";
import { Plant } from "../components/Plant";
import { developments } from "../lib/developments";
import { inOrder, inquiries, trees } from "../lib/inquiries";
import { plantData } from "../lib/plant/data";
import { labelHtml } from "../lib/render";
import { kindName, loadAtom } from "../lib/repo";

export default function Home() {
  const data = plantData();
  return (
    <main>
      <h1 className="sr">Archē, an open mathematical library</h1>
      <Plant data={data}>
        {trees.map((t, i) => (
          <section key={t.name} className="listing__tree">
            <h2 className="t-h1">{t.title}</h2>
            <p className="quiet">The texts are drafts.</p>
            {data.trees[i].chapters && (
              <p>
                <Link href={data.trees[i].chapters.href}>{data.trees[i].chapters.label}</Link>
              </p>
            )}
            {inquiries()
              .filter((q) => q.tree === t.name)
              .map((q) => (
                <article key={q.name}>
                  <h3 className="t-h2">
                    <Link href={`/inquiry/${q.name}`} prefetch={false}>
                      {q.title}
                    </Link>
                  </h3>
                  <p className="quiet">{q.question}</p>
                  <ol>
                    {inOrder(q).map((m) => {
                      const shows = m.gathered?.shows ?? (m.dev ? developments().get(m.dev)!.shows : []);
                      return (
                        <li key={m.handle} data-role={m.role}>
                          <MemberLink m={m} />
                          {shows.length > 0 && (
                            <>
                              {m.role !== "spine" && <span className="tag">{m.role}</span>}
                              <details>
                                <summary>What it is built from</summary>
                                <ul>
                                  {shows.map((a) => (
                                    <li key={a}>
                                      <Link href={`/atom/${a}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(a) }} />
                                      <span className="tag">{kindName(loadAtom(a)?.kind ?? "")}</span>
                                    </li>
                                  ))}
                                </ul>
                              </details>
                            </>
                          )}
                        </li>
                      );
                    })}
                  </ol>
                  <details className="joined">
                    <summary>How it is joined to other inquiries</summary>
                    <Joined q={q} level={4} />
                  </details>
                </article>
              ))}
          </section>
        ))}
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
