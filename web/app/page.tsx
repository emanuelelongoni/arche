import { headers } from "next/headers";
import { DayPage } from "../components/days/DayPage";
import { Header } from "../components/Mark";
import { dateAt } from "../lib/days/days";
import { FIRST_LOOK } from "../lib/study/trail";

/** The front page: what was chosen for this day, or the reader's own work, as they like. */
export default async function Home() {
  // Vercel says where a request comes from. The browser puts it right if that was a wrong guess.
  const zone = (await headers()).get("x-vercel-ip-timezone");
  const now = Date.now();
  return (
    <>
      <script dangerouslySetInnerHTML={{ __html: FIRST_LOOK }} />
      <Header />
      <DayPage home date={dateAt(now, zone ?? "Europe/Rome")} />
    </>
  );
}
