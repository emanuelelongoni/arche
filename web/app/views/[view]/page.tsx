import type { Metadata } from "next";
import { Header } from "../../../components/Mark";
import { ViewBar } from "../../../components/views/ViewBar";
import { Cloth } from "../../../components/views/Cloth";
import { View } from "../../../components/views/View";
import { VIEWS, viewNames, type ViewName } from "../../../lib/views/types";
import "../views.css";

type Props = { params: Promise<{ view: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => viewNames.map((view) => ({ view }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  return { title: VIEWS[(await params).view as ViewName].title };
}

/** The whole catalogue in one order. */
export default async function ViewPage({ params }: Props) {
  const view = (await params).view as ViewName;
  return (
    <>
      <Header />
      <main className="view light-day" data-view={view}>
        <div className="page-tools">
          <ViewBar here={`/views/${view}`} />
        </div>
        {view === "is-proved-by" ? <Cloth /> : <View key={view} view={view} />}
      </main>
    </>
  );
}
