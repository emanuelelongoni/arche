"use client";

import { useEffect, useRef } from "react";
import { THROW, photograph } from "./draw";

/** The opening picture of the lab: one throw on one plate, as a stroboscope would show it. */
export function StrobePlate({ title }: { title: string }) {
  const plate = useRef<HTMLCanvasElement>(null);
  useEffect(() => {
    const c = plate.current!;
    let width = 0;
    const o = new ResizeObserver(() => {
      // The plate is made anew only for another width: on a phone the height changes with every scroll.
      if (c.clientWidth === width) return;
      width = c.clientWidth;
      photograph(c);
    });
    o.observe(c);
    return () => o.disconnect();
  }, []);
  const caption = (rate: number) => `One throw of ${THROW.seconds} seconds, lit ${rate} times a second. Calculated, not photographed. Follow the red end of the pin.`;
  return (
    <section className="strobe">
      <canvas ref={plate} role="img" aria-label="A thrown book, caught many times along its arc by a flashing light, turning over on the way" />
      <h1>{title}</h1>
      <p className="strobe__wide">{caption(THROW.wide)}</p>
      <p className="strobe__narrow">{caption(THROW.narrow)}</p>
    </section>
  );
}
