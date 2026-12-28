import type { Metadata } from "next";
import { Allow } from "../../../components/account/Connect";
import { Header } from "../../../components/Mark";

export const metadata: Metadata = { title: "Let an assistant see your study?" };

export default function AllowPage() {
  return (
    <>
      <Header />
      <main className="page page--account">
        <h1 className="t-h1">Let an assistant see your study?</h1>
        <Allow />
      </main>
    </>
  );
}
