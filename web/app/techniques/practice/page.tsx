import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../../components/Mark";
import { Recognise } from "../../../components/study/Recognise";
import { exerciseSets } from "../../../lib/techniques";

export const metadata: Metadata = { title: "What would you try?" };

export default function PracticePage() {
  return (
    <>
      <Header>
        <nav className="crumbs" aria-label="Where you are">
          <Link href="/techniques">Techniques</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head">
          <h1 className="t-h1">What would you try?</h1>
          <p>Look at a theorem and at nothing else. Which of the four descriptions fits it? Then see what its proofs do. A theorem often has several proofs, so more than one may fit, and yours may be missing here.</p>
        </header>
        <Recognise sets={exerciseSets().length} />
      </main>
    </>
  );
}
