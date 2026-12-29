import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { ContinueJourney } from "../../components/study/ContinueJourney";
import { Next } from "../../components/study/Next";

export const metadata: Metadata = { title: "What next?" };

export default function NextPage() {
  return (
    <>
      <Header />
      <main className="page page--desk">
        <h1 className="t-h1">What next?</h1>
        <ContinueJourney>
          <p><a href="/way">Find your way</a> · <a href="/way#journey">Your journey</a></p>
          <Next />
        </ContinueJourney>
        <p className="quiet">
          Between two readings: <Link href="/techniques/practice">look at a theorem and say what you would try</Link>.
        </p>
      </main>
    </>
  );
}
