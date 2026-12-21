import Link from "next/link";
import { Plant } from "../components/Plant";
import { inOrder, inquiries } from "../lib/inquiries";
import { developments } from "../lib/developments";
import { plantData } from "../lib/plant/data";
import { inline, titleHtml } from "../lib/render";
import { kindName, loadAtom } from "../lib/repo";

export default function Home() {
  return (
    <main>
      <h1 className="sr">Archē, an open mathematical library</h1>
      <Plant data={plantData()}>
        {inquiries().map((q) => (
          <article key={q.name}>
            <h2 className="t-h2">
              <Link href={`/inquiry/${q.name}`}>{q.title}</Link>
            </h2>
            <p className="quiet">{q.question}</p>
            <ol>
              {inOrder(q).map((m) => {
                const d = m.dev ? developments().get(m.dev) : undefined;
                return (
                  <li key={m.handle} data-role={m.role}>
                    {d ? (
                      <>
                        <Link href={`/read/${d.id}`} prefetch={false}>
                          {d.title}
                        </Link>
                        {m.role !== "spine" && <span className="tag">{m.role}</span>}
                        <details>
                          <summary>{d.shows.length} atoms</summary>
                          <ul>
                            {d.shows.map((a) => (
                              <li key={a}>
                                <Link href={`/atom/${a}`} prefetch={false} dangerouslySetInnerHTML={{ __html: titleHtml(a) }} />
                                <span className="tag">{kindName(loadAtom(a)?.kind ?? "")}</span>
                              </li>
                            ))}
                          </ul>
                        </details>
                      </>
                    ) : (
                      <>
                        <span className="quiet" dangerouslySetInnerHTML={{ __html: inline(m.question) }} />
                        <span className="tag">planned</span>
                      </>
                    )}
                  </li>
                );
              })}
            </ol>
          </article>
        ))}
      </Plant>
    </main>
  );
}
