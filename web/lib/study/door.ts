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
/** The choice, and how to change it. Null until this browser has been asked. */
export function useDoor(): [Door | null, (d: Door) => void] {
  const [door, set] = useState<Door | null>(null);
  // Heard again whenever something arrives from another device.
  const papers = useAll();
  useEffect(() => {
    const d = here();
    document.documentElement.dataset.door = d;
    set(d);
  }, []);
  useEffect(() => {
    const kept = papers?.find((p) => p.id === ID)?.kind;
    if (isDoor(kept) && kept !== here()) hang(kept), set(kept);
  }, [papers]);
  const choose = (d: Door) => {
    hang(d);
    set(d);
    void load(ID).then((p) => save({ ...(p ?? blank(ID, "What the front page opens with")), kind: d }));
  };
  return [door, choose];
}
