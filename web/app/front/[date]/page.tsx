import { notFound } from "next/navigation";
import { DayPage } from "../../../components/days/DayPage";
import { Header } from "../../../components/Mark";
import { Hello, Welcome } from "../../../components/Welcome";
import { shownOn } from "../../../lib/days/days";
import { FIRST_LOOK } from "../../../lib/study/trail";
import { facts } from "../../../lib/welcome";
import "../../days.css";

type Props = { params: Promise<{ date: string }> };

// Made once for each date, when the first reader comes on that date, and kept near the readers from then on.
export const dynamic = "force-static";
export const generateStaticParams = () => [];

/**
 * The signed-out home. The proxy chooses the date for guests and serves /way for signed-in readers.
 */
export default async function Home({ params }: Props) {
  const { date } = await params;
  if (!shownOn(date)) notFound();
  return (
    <>
      <script dangerouslySetInnerHTML={{ __html: FIRST_LOOK }} />
      <Header account />
      <DayPage home date={date} hello={<Hello />} welcome={<Welcome facts={facts()} date={date} />} />
    </>
  );
}
