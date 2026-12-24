import type { Metadata } from "next";
import { Board } from "../../../components/study/Board";

export const metadata: Metadata = { title: "Whiteboard" };

export default async function BoardPage({ params }: { params: Promise<{ id: string }> }) {
  const { id } = await params;
  return <Board key={id} id={id} />;
}
