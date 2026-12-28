import { Plate, path, W } from "./Plate";

const odd = Array.from({ length: 20 }, (_, i) => 2 * i + 1);
const even = Array.from({ length: 10 }, (_, i) => 2 * i + 2);

export function Books() {
  const x = (i: number) => 14 + i * 23.2;
  return (
    <Plate
      height={318}
      says="Twenty bars upwards for the payments received, from one euro down to a thirty-ninth, and ten bars downwards for those given back, from a half to a twentieth. You have received the first ten, your friend all twenty."
      caption="Both of you have given back ten times. You have received the ten pale payments, and your friend these and the ten dark ones."
    >
      {odd.map((n, i) => (
        <rect key={n} className={i < 10 ? "soft edge" : "fa"} x={x(i)} y={190 - 170 / n} width={17} height={170 / n} />
      ))}
      <path className="l" d={path([[8, 190], [W - 6, 190]])} />
      {even.map((n, i) => (
        <rect key={n} className="fq edge" x={x(i)} y={191} width={17} height={170 / n} />
      ))}
      <text x={x(0) + 26} y={36}>1 euro</text>
      <text className="tq" x={x(1) + 26} y={150}>⅓</text>
      <text x={x(10)} y={132} className="ta">the advance,</text>
      <text x={x(10)} y={153} className="ta">1/21 to 1/39</text>
      <text x={x(0)} y={296} className="tq">½</text>
      <text x={x(5)} y={236} className="tq">given back by both,</text>
      <text x={x(5)} y={257} className="tq">½ to 1/20</text>
    </Plate>
  );
}

/** What is in the purse after each payment, if `take` are received before one is given back. */
function purse(take: number, count: number) {
  let [total, up, down] = [0, 1, 2];
  return Array.from({ length: count }, (_, n) => {
    if (n % (take + 1) < take) {
      total += 1 / up;
      up += 2;
    } else {
      total -= 1 / down;
      down += 2;
    }
    return total;
  });
}

export function TwoPurses() {
  const count = 45;
  const x = (n: number) => 40 + (n * (W - 40 - 66)) / count;
  const y = (v: number) => 262 - 172 * v;
  const line = (take: number) => path([0, ...purse(take, count)].map((v, n) => [x(n), y(v)]));
  return (
    <Plate
      height={290}
      says="Two zigzag lines over the first forty-five payments. Yours closes in on 0.69 euros, your friend’s on 1.04."
      caption="Both purses over the first forty-five payments. Each settles down, but not at the same height."
    >
      <path className="q" d={`${path([[40, 14], [40, y(0)], [W - 66, y(0)]])}${path([[36, y(1)], [40, y(1)]])}`} />
      {[Math.LN2, 1.5 * Math.LN2].map((v) => (
        <path key={v} className="q dash" d={path([[40, y(v)], [W - 60, y(v)]])} />
      ))}
      <path className="l wide" d={line(2)} />
      <path className="a wide" d={line(1)} />
      <text x={30} y={y(1) + 5} textAnchor="end">1</text>
      <text x={30} y={y(0) + 5} textAnchor="end">0</text>
      <text x={W - 54} y={y(1.5 * Math.LN2) - 2}>friend</text>
      <text x={W - 54} y={y(1.5 * Math.LN2) + 18}>1.04</text>
      <text className="ta" x={W - 54} y={y(Math.LN2) - 2}>you</text>
      <text className="ta" x={W - 54} y={y(Math.LN2) + 18}>0.69</text>
    </Plate>
  );
}

export function Salt() {
  const at = (i: number, j: number, k: number) => [W / 2 + 100 * i + 46 * j, 172 - 100 * k + 32 * j];
  const three = [-1, 0, 1];
  // j runs from the back to the front, so that the near ones cover the far ones.
  const balls = three.flatMap((j) => three.flatMap((k) => three.map((i) => ({ i, j, k, d: i * i + j * j + k * k }))));
  const rods = three.flatMap((a) => three.flatMap((b) => [[[-1, a, b], [1, a, b]], [[a, -1, b], [a, 1, b]], [[a, b, -1], [a, b, 1]]]));
  return (
    <Plate
      height={360}
      says="A piece of the salt crystal, three by three by three. Around the charge in the middle lie six of the other kind, twelve of its own kind at the edges, and eight of the other kind at the corners."
      caption="Around the charge in the middle: six of the other kind (1), then twelve of its own (2), then eight of the other again (3)."
    >
      <path className="q" d={rods.map(([a, b]) => path([at(a[0], a[1], a[2]), at(b[0], b[1], b[2])])).join("")} />
      {balls.map(({ i, j, k, d }) => {
        const [cx, cy] = at(i, j, k);
        const other = d % 2 === 1;
        return (
          <g key={`${i}${j}${k}`}>
            <circle className={d === 0 ? "fi" : other ? "fa" : "g ringed"} cx={cx} cy={cy} r={d === 0 ? 19 : 15} />
            {d > 0 && (
              <text className={other ? "on" : ""} x={cx} y={cy + 5.5} textAnchor="middle">
                {d}
              </text>
            )}
          </g>
        );
      })}
    </Plate>
  );
}

/** The work for one charge of the crystal, layer by layer, with the share of a nearest neighbour as 1. */
function crystal(reach: number) {
  const balls: number[] = [];
  const cubes: number[] = [];
  for (let i = -reach; i <= reach; i++)
    for (let j = -reach; j <= reach; j++)
      for (let k = -reach; k <= reach; k++) {
        const n = i * i + j * j + k * k;
        if (n === 0) continue;
        const share = (n % 2 ? 1 : -1) / Math.sqrt(n);
        const cube = Math.max(Math.abs(i), Math.abs(j), Math.abs(k));
        cubes[cube] = (cubes[cube] ?? 0) + share;
        if (n <= reach * reach) balls[n] = (balls[n] ?? 0) + share;
      }
  const add = (layers: number[], size: (n: number) => number) => {
    let sum = 0;
    const steps: [number, number][] = [];
    layers.forEach((v, n) => steps.push([size(n), (sum += v)]));
    return steps;
  };
  return { balls: add(balls, Math.sqrt), cubes: add(cubes, (n) => n) };
}

export function BallsAndCubes() {
  const reach = 14;
  const { balls, cubes } = crystal(reach);
  const x = (r: number) => 44 + ((r - 1) * (W - 44 - 16)) / (reach - 1);
  const y = (v: number) => 178 - 8.4 * v;
  return (
    <Plate
      height={318}
      says="The sum over growing balls jumps up and down between about minus ten and plus fifteen and does not calm down. The sum over growing cubes stays close to 1.75."
      caption="The same charges, taken in by growing balls (thin line) and by growing cubes (dots). The balls reach from 1 to 14 steps, and so do the cubes from the middle to a face."
    >
      <path className="q" d={`${path([[x(1), y(-12)], [x(1), y(18)]])}${path([[x(1), y(0)], [W - 16, y(0)]])}`} />
      {[-10, 10].map((v) => (
        <path key={v} className="q dash" d={path([[x(1), y(v)], [W - 16, y(v)]])} />
      ))}
      <path className="l" d={path(balls.flatMap(([r, v], n) => (n ? [[x(r), y(balls[n - 1][1])], [x(r), y(v)]] : [[x(r), y(v)]])))} />
      {cubes.map(([n, v]) => (
        <circle key={n} className="fa" cx={x(n)} cy={y(v)} r={5} />
      ))}
      {[-10, 0, 10].map((v) => (
        <text key={v} x={36} y={y(v) + 5} textAnchor="end">{String(v).replace("-", "−")}</text>
      ))}
      <text className="tq" x={x(1)} y={306}>1 step</text>
      <text className="tq" x={W - 16} y={306} textAnchor="end">14 steps</text>
    </Plate>
  );
}
