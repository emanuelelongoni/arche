"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { used, ways } from "./more";
import { Say } from "./parts";

const SETS = [
  [1, 3, 9, 27],
  [1, 2, 4, 8],
];
const own = kept({ set: 0, m: 5 });

const Pan = ({ x, goods, weights }: { x: number; goods?: number; weights: number[] }) => {
  let at = x - 92;
  return (
    <g>
      <path className="goal" d={`M${x - 100} 170H${x + 100}M${x - 100} 170L${x} 60L${x + 100} 170`} />
      {goods !== undefined && (
        <>
          <circle className="wv-on" cx={x - 72} cy={150} r={19} />
          <text className="sym sym--on" x={x - 72} y={157}>
            {goods}
          </text>
        </>
      )}
      {weights.map((w) => {
        const wide = 24 + 5 * Math.log2(w);
        at += w === weights[0] && goods !== undefined ? 46 : 4;
        const left = at;
        at += wide;
        return (
          <g key={w}>
            <rect className="wv-green" x={left} y={168 - wide} width={wide} height={wide} rx={4} />
            <text className="sym sym--on" x={left + wide / 2} y={168 - wide / 2 + 7}>
              {w}
            </text>
          </g>
        );
      })}
    </g>
  );
};

/** Weighing a whole number, and the share of its wave in the product. */
export default function Balance() {
  const { set, m } = own.use();
  const weights = SETS[set];
  const most = weights.reduce((s, w) => s + w, 0);
  const all = ways(weights, m).sort((a, b) => used(a) - used(b));
  const first = all[0];
  const turn = m < 0 ? -1 : 1;
  const share = all.reduce((s, w) => s + 0.5 ** used(w), 0);
  const words = (w: number[]) =>
    weights
      .map((v, i) => [w[i], v])
      .filter(([s]) => s)
      .reverse()
      .map(([s, v], i) => (s < 0 ? (i ? " − " : "−") : i ? " + " : "") + v)
      .join("") || "no weight";
  return (
    <>
      <Choose names={SETS.map((s) => s.join(", "))} at={set} on={(i) => own.set({ set: i, m: Math.max(-16, Math.min(16, m)) })} label="Which weights, or frequencies" />
      <div className="duo">
        <svg viewBox="0 0 460 190" className="art art--square" role="img" aria-label={first ? `${m} is ${words(first)}` : `${m} cannot be weighed`}>
          <path className="goal" d="M110 60H350M230 60V24M218 24H242" />
          <Pan x={110} goods={Math.abs(m)} weights={first ? weights.filter((_, i) => first[i] * turn < 0) : []} />
          <Pan x={350} weights={first ? weights.filter((_, i) => first[i] * turn > 0) : []} />
        </svg>
        <Say tall="14em">
          <p>
            The frequency <Scrub value={m} min={-most - 1} max={most + 1} px={9} label="Frequency" on={(v) => own.set({ m: v })} />
            {m < 0 ? " (weigh its size, and change all signs)" : ""}
          </p>
          <p className="big">{!first ? "This cannot be weighed." : all.length === 1 ? `Only one way: ${words(first)}.` : `${all.length} ways.`}</p>
          {all.length > 1 && <p>{all.map((w) => `${dec(m, 0)} = ${words(w)}`).join(", ")}.</p>}
          <p>
            {!first
              ? "So its wave does not occur in the product, and the share is 0."
              : all.length === 1
                ? used(first)
                  ? `It uses ${used(first)} of the weights, so the share is ${used(first) === 1 ? "1/2" : `1/${2 ** used(first)}`}.`
                  : "All weights stay in the box, and the share is 1."
                : `The shares of all these ways add up to ${share}. With these frequencies one cannot read off a share from one way.`}
          </p>
        </Say>
      </div>
      <p className="lab">The product has one factor 1 + cos 2πλx for each weight λ.</p>
    </>
  );
}
