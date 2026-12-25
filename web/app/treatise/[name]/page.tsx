import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Header } from "../../../components/Mark";
import { Scene, Signs } from "../../../components/Scene";
import { SIGN, treatiseNames, treatises } from "../../../lib/treatises";
import "../treatise.css";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => treatiseNames().map((name) => ({ name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const t = treatises().get((await params).name);
  return t ? { title: t.title, description: t.question } : { title: "Not found" };
}

/** A treatise: one argument, beside one scene that the text moves. */
export default async function TreatisePage({ params }: Props) {
  const t = treatises().get((await params).name);
  if (!t) notFound();
  const last = t.sections.length - 1;
  return (
    <div className="treatise" data-style={t.name}>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={`/plan/${t.tree}#${t.plan}`}>{t.subject}</Link>
        </nav>
      </Header>
      <main>
        <Signs>
          <Scene name={t.name}>
            <section className="part">
              <div className="words">
                <p className="inq">A treatise, in draft</p>
                <h1>{t.title}</h1>
                <p className="ask">{t.question}</p>
                <div dangerouslySetInnerHTML={{ __html: t.opening }} />
              </div>
            </section>
            {t.sections.map((s, i) => (
              <section key={s.title} className="part">
                <div className="words">
                  {s.question && <p className="inq">{s.question}</p>}
                  <h2>{s.title}</h2>
                  <div dangerouslySetInnerHTML={{ __html: s.html }} />
                  {i === last && (
                    <>
                      <h3>What it rests on</h3>
                      <div dangerouslySetInnerHTML={{ __html: t.needs }} />
                      <p>
                        What a reader must take on trust is marked where it stands, in {t.trust === 1 ? "one place" : `${t.trust} places`}.{" "}
                        <span className="in" dangerouslySetInnerHTML={{ __html: SIGN }} /> means that Lean, a program that checks proofs, has checked the sentence before it. Press the sign
                        to read what exactly was checked. {t.theorems} theorems stand behind this page. They show that the sentences are true, not that the proofs are told well.
                      </p>
                      <p>The text is a draft, written by AI. No independent reader has reviewed it.</p>
                    </>
                  )}
                </div>
              </section>
            ))}
          </Scene>
        </Signs>
      </main>
    </div>
  );
}
