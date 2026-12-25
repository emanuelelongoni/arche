"use client";

import { useEffect, useState } from "react";
import { lampAt } from "../../lib/days/midnight";
import { Stage, type PostProps } from "./Stage";

const clock = (at: number, exact = false) => new Date(at).toLocaleTimeString("en-GB", exact ? {} : { hour: "2-digit", minute: "2-digit" });
const SHORT = 16_000;
/** Nearer to the end than this it is no longer drawn: it would only flicker. */
const LAST = 120;
const SAYS = {
  on: "But after every press that switches it on comes one that switches it off. So “on” is never the last word.",
  off: "But after every press that switches it off comes one that switches it on. So “off” is never the last word.",
  neither: "Yes. The rule speaks of every moment before the end, and of the end it says nothing. Still, some people answer “one half”, and they mean something by it.",
};

export default function Midnight({ post }: PostProps) {
  // Nothing is known of the time until the page runs in a browser.
  const [now, setNow] = useState<number | null>(null);
  const [quick, setQuick] = useState<number | null>(null);
  const [said, setSaid] = useState<keyof typeof SAYS | null>(null);
  useEffect(() => {
    let wait = 0;
    const tick = () => {
      const t = Date.now();
      setNow(t);
      wait = window.setTimeout(tick, quick ? 30 : 250);
    };
    tick();
    return () => clearTimeout(wait);
  }, [quick]);
  let lamp = { on: true, presses: 0, next: 1 };
  let over = false;
  let line = "";
  if (now !== null) {
    if (quick) {
      const left = quick + SHORT - now;
      over = left <= LAST;
      lamp = lampAt(SHORT, Math.max(left, LAST));
      line = over ? "The time is up. On, or off?" : `${(left / 1000).toFixed(1)} seconds left. Pressed ${lamp.presses} times.`;
    } else {
      const d = new Date(now);
      const from = new Date(d.getFullYear(), d.getMonth(), d.getDate()).getTime();
      const to = new Date(d.getFullYear(), d.getMonth(), d.getDate() + 1).getTime();
      lamp = lampAt(to - from, Math.max(to - now, LAST));
      line = `It is ${clock(now)}, and the lamp is ${lamp.on ? "on" : "off"}. Next press at ${clock(now + lamp.next, true)}.`;
    }
  }
  const state = over ? "over" : lamp.on ? "on" : "off";
  return (
    <Stage
      post={post}
      className={`is-${state}`}
      art={
        <svg viewBox="0 0 400 700" preserveAspectRatio="xMidYMin meet" role="img" aria-label={over ? "The lamp behind a veil" : `The lamp is ${lamp.on ? "on" : "off"}`}>
          <defs>
            <radialGradient id="glow">
              <stop offset="0" stopColor="#FFD98A" stopOpacity=".95" />
              <stop offset=".18" stopColor="#F2A93B" stopOpacity=".5" />
              <stop offset="1" stopColor="#F2A93B" stopOpacity="0" />
            </radialGradient>
          </defs>
          <circle className="lamp__glow" cx="200" cy="330" r="420" fill="url(#glow)" />
          <path d="M200 -400V222" stroke="#6E5B45" strokeWidth="4" />
          <path d="M182 216h36v40h-36z" fill="#8C7350" />
          <path d="M182 226h36M182 236h36M182 246h36" stroke="#5E4B33" strokeWidth="3" />
          <path className="lamp__glass" d="M184 256C184 282 142 296 142 344A58 58 0 0 0 258 344C258 296 216 282 216 256Z" />
          <path className="lamp__wire" d="M190 258L180 334L190 318L200 336L210 318L220 334L210 258" fill="none" strokeWidth="2.5" />
        </svg>
      }
    >
      <p className="stage__told" role={quick && !over ? undefined : "status"}>
        {said ? SAYS[said] : line}
      </p>
      <div className="stage__acts">
        {over && !said ? (
          <>
            <button type="button" className="is-main" onClick={() => setSaid("on")}>
              On
            </button>
            <button type="button" className="is-main" onClick={() => setSaid("off")}>
              Off
            </button>
            <button type="button" className="is-main" onClick={() => setSaid("neither")}>
              Nobody can say
            </button>
          </>
        ) : (
          (!quick || over) && (
            <button type="button" onClick={() => (setSaid(null), setQuick(Date.now()))}>
              {quick ? "Once more" : "A whole day in 16 seconds"}
            </button>
          )
        )}
      </div>
    </Stage>
  );
}
