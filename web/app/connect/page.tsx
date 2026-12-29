import type { Metadata } from "next";
import { Connect } from "../../components/account/Connect";
import { Header } from "../../components/Mark";

export const metadata: Metadata = { title: "Connect your assistant" };

export default function ConnectPage() {
  return (
    <>
      <Header />
      <main className="page page--account">
        <h1 className="t-h1">Connect your assistant</h1>
        <Connect />
      </main>
    </>
  );
}
