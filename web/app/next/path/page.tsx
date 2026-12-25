import type { Metadata } from "next";
import { Header } from "../../../components/Mark";
import { Paths } from "../../../components/study/Path";

export const metadata: Metadata = { title: "Your path" };

export default function PathPage() {
  return (
    <>
      <Header />
      <main className="page page--desk">
        <h1 className="t-h1">Your path</h1>
        <Paths />
      </main>
    </>
  );
}
