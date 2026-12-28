import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { Reports } from "../../components/foot/Reports";

export const metadata: Metadata = { title: "Reported mistakes" };

export default function ReportsPage() {
  return (
    <>
      <Header />
      <main className="page">
        <h1 className="t-h1">Reported mistakes</h1>
        <Reports />
      </main>
    </>
  );
}
