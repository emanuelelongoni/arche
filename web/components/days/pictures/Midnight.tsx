import { Arrow, Plate, path, W } from "./Plate";

/** When the lamp is switched, as parts of the time before midnight: 0, 1/2, 3/4, … */
const presses = Array.from({ length: 12 }, (_, n) => 1 - 0.5 ** n);
const stretches = presses.slice(0, -1).map((from, n) => ({ from, to: presses[n + 1], lit: n % 2 === 0 }));

function Strip({ x, y, width, height }: { x: number; y: number; width: number; height: number }) {
  return (
    <>
      {stretches.map((s) => (
        <rect key={s.from} className={s.lit ? "fa" : "g"} x={x + s.from * width} y={y} width={(s.to - s.from) * width} height={height} />
      ))}
      <rect className="q" x={x} y={y} width={width} height={height} />
    </>
  );
}

export function LampDay() {
  const [x, width] = [16, W - 32];
  return (
    <Plate
      height={224}
      says="The day of the lamp as a strip: lit until noon, dark until six, lit until nine, dark until half past ten, and so on in ever shorter stretches. Below, the last six hours drawn at full width look exactly the same."
      caption="The lamp’s day, and under it the last six hours, drawn four times as wide. It is the same picture. Whoever looks closer at midnight sees no more than before."
    >
      <text x={x} y={20}>midnight</text>
      <text x={x + width / 2} y={20} textAnchor="middle">noon</text>
      <text x={x + 0.75 * width} y={20} textAnchor="middle">six</text>
      <text x={x + 0.875 * width} y={20} textAnchor="middle">nine</text>
      <Strip x={x} y={32} width={width} height={48} />
      <path className="q dash" d={`${path([[x + 0.75 * width, 80], [x, 134]])}${path([[x + width, 80], [x + width, 134]])}`} />
      <Strip x={x} y={134} width={width} height={48} />
      <text x={x} y={206}>six</text>
      <text x={x + width / 2} y={206} textAnchor="middle">nine</text>
      <text x={x + 0.75 * width} y={206} textAnchor="middle">10.30</text>
    </Plate>
  );
}

export function WalkerAndLamp() {
  const [x0, x1] = [96, 420];
  const x = (t: number) => x0 + t * (x1 - x0);
  const lamp = stretches.flatMap((s) => [[x(s.from), s.lit ? 206 : 256], [x(s.to), s.lit ? 206 : 256]]);
  return (
    <Plate
      height={300}
      says="Two graphs over the same time. The walker’s way is a line that rises to one point at the end. The lamp jumps between on and off faster and faster, and at the end two empty circles stand, one at on and one at off."
      caption="The walker’s way leads to one place. The lamp’s way leads nowhere: both ends are open."
    >
      <path className="q dash" d={presses.slice(1, 7).map((t) => path([[x(t), 150 - 120 * t], [x(t), 256]])).join("")} />
      <path className="q" d={path([[x0, 150], [x1, 150]])} />
      <path className="q" d={path([[x1, 20], [x1, 272]])} />
      <path className="l wide" d={path([[x0, 150], [x1, 30]])} />
      {presses.slice(0, 7).map((t) => (
        <circle key={t} className="fi" cx={x(t)} cy={150 - 120 * t} r={4} />
      ))}
      <circle className="fi" cx={x1} cy={30} r={7} />
      <text x={x0 - 12} y={155} textAnchor="end">start</text>
      <text x={x0 - 12} y={35} textAnchor="end">one mile</text>
      <path className="a wide" d={path(lamp)} />
      {[206, 256].map((y) => (
        <circle key={y} className="a hollow" cx={x1} cy={y} r={7} />
      ))}
      <text x={x0 - 12} y={211} textAnchor="end">on</text>
      <text x={x0 - 12} y={261} textAnchor="end">off</text>
      <text x={x1} y={293} textAnchor="middle">midnight</text>
    </Plate>
  );
}

/** Each bounce takes seven tenths of the time of the one before, so it rises to 49 hundredths of the height. */
export function TwoBalls() {
  const [x0, x1, keep] = [20, 430, 0.7];
  const bounces = Array.from({ length: 16 }, (_, n) => ({ from: 1 - keep ** n, to: 1 - keep ** (n + 1), high: 0.49 ** n }));
  const x = (t: number) => x0 + t * (x1 - x0);
  const row = (floor: number, litOnFloor: boolean) => (
    <g>
      <path
        className={litOnFloor ? "q wide" : "a wide"}
        d={bounces.map((b) => `M${x(b.from).toFixed(1)} ${floor}Q${x((b.from + b.to) / 2).toFixed(1)} ${(floor - 170 * b.high).toFixed(1)} ${x(b.to).toFixed(1)} ${floor}`).join("")}
      />
      <path className="l" d={path([[x0 - 10, floor + 8], [W - 8, floor + 8]])} />
      {bounces.slice(0, 9).map((b) => (
        <circle key={b.from} className={litOnFloor ? "fa" : "fq"} cx={x(b.from)} cy={floor} r={4.5} />
      ))}
      {litOnFloor && <circle className="glow" cx={x1} cy={floor - 5} r={26} />}
      <circle className={litOnFloor ? "fa" : "g ring"} cx={x1} cy={floor - 5} r={11} />
      <text x={x1} y={floor - 42} textAnchor="middle">{litOnFloor ? "on" : "off"}</text>
    </g>
  );
  return (
    <Plate
      height={270}
      says="Two balls bounce lower and lower and come to rest. The first makes the lamp shine whenever it touches the floor, and at the end the lamp is on. The second makes it shine whenever it is in the air, and at the end the lamp is off."
      caption="Above, the lamp shines while the ball touches the plate. Below, it shines while the ball is in the air. Both lamps go on and off endlessly often, and both balls come to rest."
    >
      {row(104, true)}
      {row(240, false)}
    </Plate>
  );
}

const Gem = ({ x, y }: { x: number; y: number }) => (
  <g transform={`translate(${x} ${y})`}>
    <path className="fa" d="M-13 -5L-7 -13H7L13 -5L0 13Z" />
    <path className="cut" d="M-13 -5H13M-7 -13L-4 -5L0 13L4 -5L7 -13M-4 -5L0 -13L4 -5" />
  </g>
);

export function Jewel() {
  const years = [1, 2, 3, 4, 5, 6, 7, 8];
  const x = (n: number) => 98 + (n - 1) * 47;
  const y = (n: number) => (n % 2 ? 40 : 104);
  return (
    <Plate
      height={164}
      says="A jewel goes to and fro between two houses, a year in each, for ever."
      caption="Every year one of the two families has the whole jewel, and never does either have half of it."
    >
      {[40, 104].map((h, i) => (
        <g key={h}>
          <path className="l" d={`M18 ${h + 18}V${h - 6}L37 ${h - 22}L56 ${h - 6}V${h + 18}Z`} />
          <text x={37} y={h + 12} textAnchor="middle">{i ? "B" : "A"}</text>
          <path className="q" d={path([[72, h + 20], [W - 10, h + 20]])} />
        </g>
      ))}
      {years.map((n) => (
        <g key={n}>
          {n < 8 && <Arrow className="q" from={[x(n) + 10, y(n) + (n % 2 ? 15 : -14)]} to={[x(n + 1) - 10, y(n + 1) + (n % 2 ? -14 : 15)]} />}
          <Gem x={x(n)} y={y(n)} />
          <text className="tq" x={x(n)} y={152} textAnchor="middle">{n}</text>
        </g>
      ))}
      <text className="tq" x={37} y={152} textAnchor="middle">year</text>
      <text className="tq" x={W - 24} y={152} textAnchor="middle">…</text>
    </Plate>
  );
}

/** The averages of the first sum, of the first two, three, and so on. A zero counts as a term. */
function averages(states: number[], count: number) {
  let sum = 0;
  return Array.from({ length: count }, (_, n) => (sum += states[n % states.length]) / (n + 1));
}

export function Averages() {
  const count = 30;
  const x = (n: number) => 56 + (n * (W - 56 - 60)) / (count - 1);
  const y = (v: number) => 220 - 190 * v;
  const line = (states: number[]) => path(averages(states, count).map((v, n) => [x(n), y(v)]));
  return (
    <Plate
      height={256}
      says="Two zigzag lines of averages. Those of the lamp settle at one half, those of Callet’s sum at two thirds."
      caption="The averages of the first one, two, three and so on up to thirty sums. For the lamp they close in on ½, and for Callet’s sum with its zeros on ⅔."
    >
      <path className="q" d={`${path([[44, y(0)], [W - 60, y(0)]])}${path([[44, y(1)], [44, y(0)]])}`} />
      <path className="q dash" d={`${path([[44, y(0.5)], [W - 52, y(0.5)]])}${path([[44, y(2 / 3)], [W - 52, y(2 / 3)]])}`} />
      <path className="l wide" d={line([1, 1, 0])} />
      <path className="a wide" d={line([1, 0])} />
      <text x={34} y={y(1) + 5} textAnchor="end">1</text>
      <text x={34} y={y(0) + 5} textAnchor="end">0</text>
      <text x={W - 44} y={y(2 / 3) + 6} className="big">⅔</text>
      <text x={W - 44} y={y(0.5) + 6} className="big ta">½</text>
      <text className="tq" x={56} y={244}>1</text>
      <text className="tq" x={x(count - 1)} y={244} textAnchor="middle">30</text>
    </Plate>
  );
}

export function RollOver() {
  const x = (n: number) => 96 + n * 43;
  const row = (digits: string, y: number, className: string) =>
    [...digits].map((d, n) => (
      <g key={n}>
        <rect className={d === "1" ? className : "q"} x={x(n)} y={y} width={37} height={44} rx={4} />
        <text className={`big ${d === "1" ? "on" : ""}`} x={x(n) + 18.5} y={y + 30} textAnchor="middle">{d}</text>
      </g>
    ));
  return (
    <Plate
      height={196}
      says="Eight ones in eight places. One is added, all eight places turn to zero, and the one that is carried falls off on the left."
      caption="Eight places, all of them full. Add 1, and nothing is left but zeros. The 1 that is carried has no place to go."
    >
      {row("11111111", 14, "fa")}
      <text x={x(8) - 6} y={92} textAnchor="end">+ 1</text>
      <path className="l" d={path([[x(0), 108], [x(8) - 6, 108]])} />
      {row("00000000", 122, "fa")}
      <g transform="rotate(-16 50 146)" className="faint">
        <rect className="a dash" x={32} y={126} width={37} height={44} rx={4} />
        <text className="big ta" x={50.5} y={156} textAnchor="middle">1</text>
      </g>
    </Plate>
  );
}
