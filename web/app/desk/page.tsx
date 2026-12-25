import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { Desk } from "../../components/study/Desk";
import { NextLine } from "../../components/study/Next";
import { nextData } from "../../lib/next";

export const metadata: Metadata = { title: "Your desk" };

export default function DeskPage() {
  return (
    <>
      <Header />
      <main className="page page--desk">
        <h1 className="t-h1">Your desk</h1>
        <Desk>
          <NextLine data={nextData()} />
        </Desk>
      </main>
    </>
  );
}
