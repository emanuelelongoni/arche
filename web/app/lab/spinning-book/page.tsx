import type { Metadata } from "next";
import Link from "next/link";
import { StrobePlate } from "../../../components/lab/Plate";
import { SpinningBook } from "../../../components/lab/SpinningBook";
import { LETTERS } from "../../../components/lab/type";
import { Header } from "../../../components/Mark";
import { developments } from "../../../lib/developments";
import { GROWTH, PER_TEN } from "../../../lib/lab/book";
import { LABS } from "../../../lib/lab/labs";
import { md } from "../../../lib/render";
import "../../../components/lab/lab.css";

const lab = LABS.find((l) => l.name === "spinning-book")!;
export const metadata: Metadata = { title: lab.title, description: lab.question };

const WHY = `Write $I_1 < I_2 < I_3$ for the moments of inertia about the long, the middle and the short axis: how much the book resists being turned about each of them. Let $\\omega$ be the rate of the spin about the middle axis, and $x$ the small part of the spin about one of the other two. To first order Euler’s equations say

$$x'' = \\lambda^2x , \\qquad \\lambda^2 = \\omega^2\\,\\frac{(I_2 - I_1)(I_3 - I_2)}{I_1I_3} .$$

Both brackets are positive, so $x$ is a sum of a part that grows like $e^{\\lambda t}$ and one that dies out like $e^{-\\lambda t}$. For a spin about the long or the short axis the same calculation has exactly one bracket with the other sign. Then $x'' = -\\mu^2x$, and the tilt only sways. *That is why it is the middle one.*

What grows like $e^{\\lambda t}$ needs the time $\\frac{\\ln 10}\\lambda$ longer if it begins ten times smaller. After a turnover the tilt dies down again, and this takes longer by as much. So each factor of ten costs nearly $\\frac{2\\ln 10}\\lambda$. For this book, at one turn a second, $\\lambda$ is ${GROWTH.toFixed(2)} per second, and the cost is ${PER_TEN.toFixed(2)} s.`;

/** The lab of the book that turns over. */
export default function SpinningBookPage() {
  return (
    <div className={`labs ${LETTERS}`} data-style="lab">
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/lab">The labs</Link>
        </nav>
      </Header>
      <main>
        <StrobePlate title={lab.title} />
        <SpinningBook
          why={
            <>
              <div dangerouslySetInnerHTML={{ __html: md(WHY) }} />
              {lab.readings.map((id) => (
                <p key={id}>
                  The law with two eigenvalues, one that pulls in and one that pushes out, is treated in <Link href={`/read/${id}`}>{developments().get(id)?.title}</Link>
                </p>
              ))}
            </>
          }
        />
        <section className="lab__dark">
          <div className="lab__wrap lab__real">
            <h2>Now do it with a real book</h2>
            <div>
              <p>The motion on the bench is calculated from Euler’s equations. Whether a real book obeys them, only a real throw can say.</p>
              <p>
                A phone will do better than a book: it carries a sensor for its own spin. Thrown over a bed, with the free app phyphox recording, it gives a curve like the one under the bench, with your hand and the air in it. <a href="https://arxiv.org/abs/2011.02024">Physicists have done this and published the comparison.</a>
              </p>
              <p className="lab__small">This text is a draft.</p>
            </div>
          </div>
        </section>
      </main>
    </div>
  );
}
