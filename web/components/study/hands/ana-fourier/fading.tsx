"use client";

import { kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { Begin, drawn, FLAT, HILL, path, Pull, py, ROUGH, Say, W, type Given } from "./parts";
import { constant, mean, shares, sum, value } from "./waves";

const PATTERN: Given = { name: "a fine pattern", h: [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1].map((v) => v * 1.2 - 0.6) };
const own = kept({ h: ROUGH.h, part: 87, n: 6 });
/** A power of 2 in words that stay short. */
const small = (e: number) => {
  const v = 2 ** -e;
  if (v >= 0.001) return dec(v, 3);
  const p = Math.floor(Math.log10(v));
  return (
    <>
      {dec(v / 10 ** p, 1)} · 10<sup>−{-p}</sup>
    </>
  );
};
/** A large factor, rounded, with the power of 10 beside it. */
const large = (v: number) => {
  if (v < 1000) return dec(v, v < 100 ? 2 : 0);
  const [m, e] = v.toExponential(1).split("e+");
  return (
    <>
      about {m} · 10<sup>{e}</sup>
    </>
  );
};

/** The zeros of cos(2πnx) on the round. */
const zeros = (n: number) => Array.from({ length: 2 * n }, (_, k) => (2 * k + 1) / (4 * n));
/** cos(2πnx), measured from the next zero, so that it is exactly 0 there. It may be multiplied by a very large factor. */
const wave = (n: number, x: number) => {
  const k = Math.floor(2 * n * x);
  const d = x - (2 * k + 1) / (4 * n);
  return Math.abs(d) < 1e-9 ? 0 : (k % 2 ? 1 : -1) * Math.sin(2 * Math.PI * n * d);
};

/** A temperature on the ring that evens out, and the attempt to go back. */
export default function Fading({ show = "on" }: { show?: "on" | "back" }) {
  const { h, part, n } = own.use();
  const back = show === "back";
  const halvings = -Math.log2(part / 100);
  const now = (x: number) => sum(shares(h, 40), x, (m) => 2 ** (-halvings * m * m));
  const error = 0.001 * 2 ** (halvings * n * n);
  // Around each zero of the error the line crosses the drawing within this distance.
  const near = Math.min(1 / 480, Math.max(1e-6, 9 / (2 * Math.PI * n * error)));
  return (
    <>
      <p>{back ? "This is the ring from above, some time later. Only its present temperature is measured, and the beginning is computed from it. You may change everything here, too." : "Draw the temperature along the ring. Then let time pass. Or begin with"}</p>
      <Begin given={[ROUGH, HILL, PATTERN, FLAT]} h={h} set={(x) => own.set({ h: x })} />
      <div className="duo">
        <Pull h={h} set={(x) => own.set({ h: x })} label="The temperature at the beginning and now">
          <path className="wv-edge" d={`M14 ${py(mean(h))}H${W - 14}`} />
          <path className="wv-f" d={drawn(h)} />
          {part < 100 && <path className="wv-t" d={path(now)} />}
          {back && (
            <clipPath id="wv-ring">
              <rect x={0} y={4} width={W} height={252} />
            </clipPath>
          )}
          {back && <path className="wv-s" clipPath="url(#wv-ring)" d={path((x) => value(h, x) + error * wave(n, x), undefined, undefined, zeros(n).flatMap((z) => [z - near, z, z + near]))} />}
        </Pull>
        <Say tall={back ? "13em" : "11em"}>
          <p>
            The wave with one crest has come down to <Scrub value={part} min={5} max={100} px={5} label="What is left of the first wave" show={(v) => `${v} %`} on={(v) => own.set({ part: v })} />.
          </p>
          {!back && <p className="big">{constant(h) ? "The ring is evenly warm. Nothing happens." : part === 100 ? "This is the beginning." : "The corners are gone, and the average stays."}</p>}
          {!back && <p>
            What is left of a wave with 2, 5, 10 crests: {small(4 * halvings)}, {small(25 * halvings)}, {small(100 * halvings)}.
          </p>}
          {back && (
            <p>
              Suppose you measured the present wave with <Scrub value={n} min={1} max={10} px={16} label="Crests of the wave with the error" on={(v) => own.set({ n: v })} /> {n === 1 ? "crest" : "crests"} wrongly, by 0.001. Going back multiplies this by{" "}
              {large(2 ** (halvings * n * n))}. {error > 0.5 ? "At some places the past that you compute is off by more than 0.5." : error > 0.05 ? "One can see it." : "That does little harm yet."}
            </p>
          )}
        </Say>
      </div>
      <p className="lab">Dark: the beginning. Green: now. Dotted: the average.{back ? " Orange: the beginning, computed back from now with this one error." : ""}</p>
    </>
  );
}
