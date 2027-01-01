import { Arrow, Plate, path, W } from "./Plate";

const pair = (x: number, y: number) => ((x + y) * (x + y + 1)) / 2 + x;

export function Board() {
  const size = 6;
  const cell = 58;
  const at = (x: number, y: number): [number, number] => [92 + x * cell, 30 + (size - 1 - y) * cell];
  const all = Array.from({ length: size * size }, (_, i) => [i % size, Math.floor(i / size)]);
  return (
    <Plate
      height={384}
      says="The board of pairs. The numbers run along slanting lines from the top left to the bottom right: 0; 1, 2; 3, 4, 5; and so on. The pair 2, 3 has the number 17."
      caption="Two to the right, three up: the pair (2, 3) has the number 17. Before its line there are 1 + 2 + 3 + 4 + 5 pairs."
    >
      {Array.from({ length: size }, (_, s) => (
        <Arrow key={s} className={s === 5 ? "a" : "q"} from={[at(0, s)[0] - 21, at(0, s)[1] - 21]} to={[at(s, 0)[0] + 23, at(s, 0)[1] + 23]} />
      ))}
      {all.map(([x, y]) => {
        const [cx, cy] = at(x, y);
        const it = x === 2 && y === 3;
        return (
          <g key={`${x},${y}`} className={x + y > 5 ? "faint" : undefined}>
            <circle className={it ? "fa" : "g"} cx={cx} cy={cy} r={it ? 19 : 15} />
            <text className={it ? "on" : ""} x={cx} y={cy + 6} textAnchor="middle">{pair(x, y)}</text>
          </g>
        );
      })}
      {Array.from({ length: size }, (_, n) => (
        <g key={n}>
          <text className={n === 2 ? "ta" : "tq"} x={at(n, 0)[0]} y={376} textAnchor="middle">{n}</text>
          <text className={n === 3 ? "ta" : "tq"} x={44} y={at(0, n)[1] + 6} textAnchor="middle">{n}</text>
        </g>
      ))}
    </Plate>
  );
}

export function Weaving() {
  const [first, second] = ["3701", "9425"];
  const x = (n: number) => 86 + n * 46;
  return (
    <Plate
      height={212}
      says="The digits of 0.3701 and of 0.9425 go in turn into one number, 0.39742015."
      caption="Two threads, one cloth. Take every second digit, beginning with the first, and you have the one number again. The digits left over give the other."
    >
      {[first, second].map((digits, t) =>
        [...digits].map((_, i) => {
          const n = 2 * i + t;
          return <path key={`${t}${i}`} className={t ? "l" : "a wide"} d={t ? path([[x(n), 162], [x(n), 122]]) : path([[x(n), 48], [x(n), 88]])} />;
        }),
      )}
      {[...first].map((d, i) => <text key={i} className="big ta" x={x(2 * i)} y={38} textAnchor="middle">{d}</text>)}
      {[...second].map((d, i) => <text key={i} className="big" x={x(2 * i + 1)} y={186} textAnchor="middle">{d}</text>)}
      <text className="big ta" x={54} y={38} textAnchor="end">0.</text>
      <text className="big" x={54} y={186} textAnchor="end">0.</text>
      <text className="big" x={54} y={113} textAnchor="end">0.</text>
      {[...first].flatMap((d, i) => [d, second[i]]).map((d, n) => (
        <g key={n}>
          <rect className={n % 2 ? "g frame" : "fa"} x={x(n) - 18} y={86} width={36} height={38} />
          <text className={`big ${n % 2 ? "" : "on"}`} x={x(n)} y={113} textAnchor="middle">{d}</text>
        </g>
      ))}
      <text className="big tq" x={x(8) - 14} y={113}>…</text>
    </Plate>
  );
}

export function Torn() {
  const [left, top, side] = [120, 20, 230];
  const at = (x: number, y: number): [number, number] => [left + x * side, top + (1 - y) * side];
  // 0.49, 0.4999, 0.499999 on the line are the points (0.4, 0.9), (0.49, 0.99), (0.499, 0.999) of the square.
  const near = [[0.4, 0.9], [0.49, 0.99], [0.499, 0.999]];
  // The line is drawn from 0.48 to 0.52.
  const on = (v: number) => left + ((v - 0.48) / 0.04) * side;
  return (
    <Plate
      height={352}
      says="On a short stretch of the line, 0.49 and 0.4999 lie just before 0.5. In the square their points go towards the top edge, but the point of 0.5 lies on the bottom edge."
      caption="Below, a short stretch of the line: 0.49 and 0.4999 run up to 0.5. In the square their points, and that of 0.499999, run to the top edge, and the point of 0.5 lies at the bottom."
    >
      <rect className="q" x={left} y={top} width={side} height={side} />
      <path className="q dash" d={path([at(0.5, 1), at(0.5, 0)])} />
      {near.map(([x, y]) => <circle key={x} className="fi" cx={at(x, y)[0]} cy={at(x, y)[1]} r={5} />)}
      <circle className="fa" cx={at(0.5, 0)[0]} cy={at(0.5, 0)[1]} r={8} />
      <text x={at(0.4, 0.9)[0] - 12} y={at(0.4, 0.9)[1] + 6} textAnchor="end">0.49</text>
      <text className="ta" x={at(0.5, 0)[0] + 14} y={at(0.5, 0)[1] - 12}>0.5</text>
      <path className="l" d={path([[left, 302], [left + side, 302]])} />
      <circle className="fa" cx={on(0.5)} cy={302} r={8} />
      {[0.49, 0.4999].map((v) => <circle key={v} className="fi" cx={on(v)} cy={302} r={5} />)}
      <Arrow className="l" from={[on(0.49) + 10, 302]} to={[on(0.5) - 12, 302]} />
      <text className="tq" x={left} y={330} textAnchor="middle">0.48</text>
      <text x={on(0.49)} y={330} textAnchor="middle">0.49</text>
      <text className="ta" x={on(0.5)} y={330} textAnchor="middle">0.5</text>
      <text className="tq" x={left + side} y={330} textAnchor="middle">0.52</text>
    </Plate>
  );
}

export function Boxes() {
  // The number of a list: 0 for the empty one, else 1 more than the pair of its first number with the number of the rest.
  const rest = [0];
  for (const n of [1, 0, 2]) rest.push(pair(n, rest[rest.length - 1]) + 1);
  return (
    <Plate
      height={250}
      says={`Boxes in boxes. The empty list has the number 0, the list 1 has ${rest[1]}, the list 0, 1 has ${rest[2]}, and the list 2, 0, 1 has ${rest[3]}.`}
      caption={`The list 2, 0, 1, packed from the inside. The empty list is 0. With the 1 in front it becomes ${rest[1]}, with the 0 in front ${rest[2]}, with the 2 in front ${rest[3]}.`}
    >
      {rest.toReversed().map((number, i) => {
        const x = 20 + i * 112;
        const inset = i * 27;
        return (
          <g key={i}>
            <rect className={i === 0 ? "a wide" : "l"} x={x} y={12 + inset} width={W - 40 - i * 112 - i * 9} height={226 - 2 * inset} rx={6} />
            <text className={i < 3 ? "big" : ""} x={x + (i < 3 ? 20 : 14)} y={i < 3 ? 133 : 144}>{["2", "0", "1", "empty"][i]}</text>
            <text className={i === 0 ? "ta" : "tq"} x={x + 14} y={12 + inset + 21}>{number}</text>
          </g>
        );
      })}
    </Plate>
  );
}

export function NotOnTheList() {
  const list = ["14159265", "71828182", "33333333", "41421356", "61803398", "69314718", "50000000"];
  const made = list.map((digits, n) => (digits[n] === "3" ? "7" : "3"));
  const x = (n: number) => 116 + n * 40;
  return (
    <Plate
      height={334}
      says="A list of seven numbers. The first digit of the first, the second digit of the second and so on are marked, and below stands a number that differs from each of them at the marked place."
      caption="Go down the slanting line and change every digit: a 3 where there is another digit, a 7 where there is a 3. The number below differs from each one in the list."
    >
      {list.map((digits, row) => (
        <g key={digits}>
          <text className="tq" x={34} y={34 + row * 36} textAnchor="end">{row + 1}</text>
          <text className="big" x={92} y={36 + row * 36} textAnchor="end">0.</text>
          {[...digits].map((d, n) => (
            <g key={n}>
              {n === row && <circle className="fa" cx={x(n)} cy={28 + row * 36} r={17} />}
              <text className={`big ${n === row ? "on" : ""}`} x={x(n)} y={36 + row * 36} textAnchor="middle">{d}</text>
            </g>
          ))}
          <text className="tq" x={x(8) - 8} y={36 + row * 36}>…</text>
        </g>
      ))}
      <path className="q" d={path([[20, 274], [W - 20, 274]])} />
      <text className="big ta" x={92} y={314} textAnchor="end">0.</text>
      {made.map((d, n) => <text key={n} className="big ta" x={x(n)} y={314} textAnchor="middle">{d}</text>)}
      <text className="ta" x={x(7) - 8} y={314}>…</text>
    </Plate>
  );
}
