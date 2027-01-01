import type { Metadata } from "next";
import { All } from "../../components/editorial/All";
import { Header } from "../../components/Mark";

export const metadata: Metadata = { title: "Editors' comments" };

export default function EditorialPage() {
  return (
    <>
      <Header />
      <main className="page">
        <h1 className="t-h1">Editors' comments</h1>
        <All />
      </main>
    </>
  );
}
