import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { Kept } from "../../components/offline/Kept";

export const metadata: Metadata = { title: "Without a connection" };

export default function OfflinePage() {
  return (
    <>
      <Header />
      <main className="page">
        <h1 className="t-h1">Without a connection</h1>
        <p>
          The last 120 pages you opened stay on this device and open without a connection. So do your desk and your whiteboards, and you can write on all of them. If you are signed in, it is sent to your account when you are connected again. The search, reviews of your answers and the reading of handwriting need a connection.
        </p>
        <Kept />
      </main>
    </>
  );
}
