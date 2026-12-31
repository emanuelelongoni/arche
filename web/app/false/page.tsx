import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { Turns } from "../../components/Turns";
import { turnsOf } from "../../lib/false";
import { claimPages } from "../../lib/falsePages";
import { labelHtml } from "../../lib/render";

export const metadata: Metadata = { title: "False claims" };

/** Theorems that many readers know, from several subjects. */
const KNOWN = ["grp.cosets.lagrange", "ana.series.rearrangement", "ana.cont.intermediate", "lin.dimension.injective-iff-surjective", "ring.factors.prime-is-irreducible", "ana.integral.uniform-limit", "prob.limits.clt", "comb.ramsey.konig", "grp.homs.first-isomorphism"];

/** What sounds right and is not, by the theorem from which it comes. */
export default function FalseClaimsPage() {
  const pages = [...claimPages().values()].filter((p) => !p.of);
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/library">Reference</Link>
        </nav>
      </Header>
      <main className="page page--techniques">
        <header className="page__head">
          <h1 className="t-h1">False claims</h1>
          <p>Each of them sounds right. Turn a theorem round, or leave out one of its assumptions, and look for what breaks before you open the answer.</p>
          <p className="draft">These texts are drafts.</p>
        </header>
        <nav className="subjects" aria-label="Subjects">
          {pages.map((p) => (
            <Link key={p.name} href={`/false/${p.name}`} prefetch={false}>
              {p.title}
            </Link>
          ))}
        </nav>
        <section className="situation">
          <h2 className="t-h2">True, and no longer true</h2>
          <ul className="cues">
            {KNOWN.map((id) => (
              <li key={id}>
                <div>
                  <Link href={`/atom/${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(id) }} />
                </div>
                <Turns turns={turnsOf(id).slice(0, 2)} />
              </li>
            ))}
          </ul>
        </section>
      </main>
    </>
  );
}
