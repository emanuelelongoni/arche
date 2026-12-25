"use client";

import type { DrillView } from "../lib/drill";
import { Drill } from "./Drill";

/** A question to try, of which nothing is kept. */
export const TryOne = ({ drill }: { drill: DrillView }) => <Drill drill={drill} onDone={() => {}} />;
