"use client";
// What the front page opens with. A choice of the reader: it is kept like all they write, so an account has it on every device,
// and in localStorage as well, so that the page can obey before it is drawn.
import { useEffect, useState } from "react";
import { drawer, reader } from "./reader";
import { blank, load, save, useAll } from "./store";
import { DOOR, usual } from "./trail";

export const DOORS = { day: "The page of the day", work: "My own work first", only: "Only my own work" } as const;
export type Door = keyof typeof DOORS;
const ID = "set:door";
const isDoor = (x: unknown): x is Door => typeof x === "string" && x in DOORS;

const here = (): Door => {
  try {
    const d = localStorage.getItem(drawer(DOOR, reader));
    return isDoor(d) ? d : usual(localStorage, drawer("", reader));
  } catch {
    return "day";
  }
};
const hang = (d: Door) => {
  try {
    localStorage.setItem(drawer(DOOR, reader), d);
  } catch {}
  document.documentElement.dataset.door = d;
};
// Whoever chooses and leaves the page at once may be gone before the choice is stored. So it is owed until then, and paid on the next page.
const OWED = `${DOOR}-owed`;
const owes = (yes?: boolean) => {
  try {
    if (yes === undefined) return !!localStorage.getItem(drawer(OWED, reader));
    if (yes) localStorage.setItem(drawer(OWED, reader), "1");
    else localStorage.removeItem(drawer(OWED, reader));
  } catch {}
  return false;
};
const store = async (d: Door) => {
  const p = await load(ID);
  await save({ ...(p ?? blank(ID, "What the front page opens with")), kind: d });
  if (here() === d) owes(false);
};
/** Stores a choice that was cut off. Every page may call it. */
export const settleDoor = async () => {
  if (owes()) await store(here()).catch(() => {});
};
/** The choice, and how to change it. Null until this browser has been asked. */
export function useDoor(): [Door | null, (d: Door) => void] {
  const [door, set] = useState<Door | null>(null);
  // Heard again whenever something arrives from another device.
  const papers = useAll();
  useEffect(() => {
    const d = here();
    document.documentElement.dataset.door = d;
    set(d);
    void settleDoor();
  }, []);
  useEffect(() => {
    const kept = papers?.find((p) => p.id === ID)?.kind;
    if (isDoor(kept) && kept !== here() && !owes()) hang(kept), set(kept);
  }, [papers]);
  const choose = (d: Door) => {
    hang(d);
    set(d);
    owes(true);
    void store(d).catch(() => {});
  };
  return [door, choose];
}
