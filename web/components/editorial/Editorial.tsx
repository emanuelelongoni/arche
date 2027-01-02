"use client";

import { useEffect, useState } from "react";
import { isEditor } from "../../lib/editorialClient";
import { whenPlaced } from "../../lib/study/quiet";
import { later } from "../later";

const Bar = later(() => import("./Bar").then((m) => m.Bar));

/** The editor's bar, on every page, for editors only. For everybody else nothing of it is fetched. */
export function Editorial() {
  const [on, set] = useState(false);
  useEffect(() => whenPlaced(() => void isEditor().then(set, () => {})), []);
  return on ? <Bar.Show off={() => set(false)} /> : null;
}
