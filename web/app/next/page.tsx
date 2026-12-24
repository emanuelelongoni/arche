import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { Next } from "../../components/study/Next";
import { nextData } from "../../lib/next";

export const metadata: Metadata = { title: "What next?" };

export default function NextPage() {
  return (
    <>
      <Header />
      <main className="page page--desk">
        <h1 className="t-h1">What next?</h1>
        <Next data={nextData()} />
      </main>
    </>
  );
}
