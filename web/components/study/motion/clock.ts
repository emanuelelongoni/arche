"use client";

import { useCallback, useEffect, useRef, useState } from "react";

/** Seconds since `start`, up to `end`. `null` before anything has been started. */
export function useClock(end: number, onTime?: (t: number, before: number) => void) {
  const [t, setT] = useState<number | null>(null);
  const [running, setRunning] = useState(false);
  const say = useRef(onTime);
  useEffect(() => {
    say.current = onTime;
  });
  useEffect(() => {
    if (!running) return;
    let frame = 0;
    let first = 0;
    let last = 0;
    const tick = (now: number) => {
      first ||= now;
      const at = Math.min((now - first) / 1000, end);
      say.current?.(at, last);
      last = at;
      setT(at);
      if (at < end) frame = requestAnimationFrame(tick);
      else setRunning(false);
    };
    frame = requestAnimationFrame(tick);
    return () => cancelAnimationFrame(frame);
  }, [running, end]);
  const start = useCallback(() => {
    setT(0);
    setRunning(true);
  }, []);
  const stop = useCallback(() => {
    setRunning(false);
    setT(null);
  }, []);
  return { t, running, start, stop };
}

/** A number with a real minus sign, and without "−0". */
export function say(x: number, digits = 1) {
  const r = Number(x.toFixed(digits));
  return `${r < 0 ? "−" : ""}${Math.abs(r)}`;
}
