"use client";

import type { NextData } from "../../lib/study/next";

let fetched: Promise<NextData> | null = null;
/** Everything about the readings, fetched once. A failure is forgotten. */
export const data = () => {
  fetched ??= fetch("/next/data").then((x) => {
    if (!x.ok) throw new Error(`${x.status}`);
    return x.json() as Promise<NextData>;
  });
  fetched.catch(() => (fetched = null));
  return fetched;
};
