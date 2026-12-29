import { Arrow, Plate, path, W } from "./Plate";

export function February() {
  const cell = 58;
  const x = (n: number) => 40 + n * cell;
  // In Sweden the 1st of February 1712 was a Thursday, since the 30th was a Friday.
  const first = 3;
  return (
    <Plate
      height={318}
      says="A calendar leaf for February 1712 in Sweden. It begins on a Thursday and ends on Friday the 30th, which is marked."
      caption="Sweden, February 1712. The last day is a Friday, the 30th."
    >
      <text className="big" x={W / 2 - 26} y={24} textAnchor="middle">February 1712</text>
      {["Mo", "Tu", "We", "Th", "Fr", "Sa", "Su"].map((d, n) => <text key={d} className="tq" x={x(n) + 24} y={58} textAnchor="middle">{d}</text>)}
      <path className="q" d={path([[x(0), 68], [x(7) - 10, 68]])} />
      {Array.from({ length: 30 }, (_, i) => {
        const place = first + i;
        const [cx, cy] = [x(place % 7) + 24, 92 + Math.floor(place / 7) * 46];
        return (
          <g key={i}>
            {i === 29 && <circle className="fa" cx={cx} cy={cy} r={22} />}
            <text className={i === 29 ? "big on" : "big"} x={cx} y={cy + 8} textAnchor="middle">{i + 1}</text>
          </g>
        );
      })}
    </Plate>
  );
}

export function Jumps() {
  const cities = [
    { city: "Rome, October 1582", days: ["Tue 2", "Wed 3", "Thu 4", "Fri 15", "Sat 16", "Sun 17"], gone: "5 to 14" },
    { city: "London, September 1752", days: ["Mon 31", "Tue 1", "Wed 2", "Thu 14", "Fri 15", "Sat 16"], gone: "3 to 13" },
  ];
  const x = (n: number) => 12 + n * 76;
  return (
    <Plate
      height={270}
      says="Two rows of days. In Rome, Thursday the 4th is followed by Friday the 15th. In London, Wednesday the 2nd is followed by Thursday the 14th. The days of the week run on without a gap."
      caption="The dates jump. The days stand side by side as always, and the week runs on. (The Monday in London is the last day of August.)"
    >
      {cities.map(({ city, days, gone }, c) => {
        const y = 42 + c * 138;
        return (
          <g key={city}>
            <text x={12} y={y - 18}>{city}</text>
            {days.map((d, n) => {
              const [week, date] = d.split(" ");
              return (
                <g key={d}>
                  <rect className={n === 2 || n === 3 ? "soft edge" : "q"} x={x(n)} y={y} width={76} height={62} />
                  <text className="tq" x={x(n) + 38} y={y + 21} textAnchor="middle">{week}</text>
                  <text className="big" x={x(n) + 38} y={y + 49} textAnchor="middle">{date}</text>
                </g>
              );
            })}
            <path className="a" d={path([[x(3), y + 62], [x(3), y + 72]])} />
            <text className="ta" x={x(3)} y={y + 89} textAnchor="middle">{`no ${gone}`}</text>
          </g>
        );
      })}
    </Plate>
  );
}

export function SameSteps() {
  const rows = [
    ["Gregorian", "2 January", "1 March"],
    ["Hebrew", "23 Tevet", "22 Adar I"],
    ["Persian", "12 Dey", "10 Esfand"],
    ["Ethiopian", "24 Tahsas", "22 Yekatit"],
  ];
  const [a, b] = [190, 410];
  return (
    <Plate
      height={246}
      says="Two days of 2027 in four calendars: 2 January and 1 March, 23 Tevet and 22 Adar I, 12 Dey and 10 Esfand, 24 Tahsas and 22 Yekatit. In all four it is 58 days from the one to the other."
      caption="Two days in 2027, each with four names. From the one to the other it is 58 days, whichever names one uses."
    >
      <path className="q" d={`${path([[a, 40], [a, 208]])}${path([[b, 40], [b, 208]])}`} />
      <circle className="fa" cx={a} cy={30} r={7} />
      <circle className="fa" cx={b} cy={30} r={7} />
      <Arrow from={[a + 14, 30]} to={[b - 14, 30]} />
      <text className="big ta" x={(a + b) / 2} y={20} textAnchor="middle">58</text>
      {rows.map(([name, one, two], n) => (
        <g key={name}>
          <text className="tq" x={8} y={78 + n * 44}>{name}</text>
          {[[a, one], [b, two]].map(([x, day]) => (
            <g key={day}>
              <rect className="g" x={+x - 52} y={60 + n * 44} width={104} height={26} />
              <text x={x} y={78 + n * 44} textAnchor="middle">{day}</text>
            </g>
          ))}
        </g>
      ))}
    </Plate>
  );
}

export function Ruler() {
  const x = (n: number) => 24 + n * 36;
  return (
    <Plate
      height={156}
      says="A piece of an endless ruler with marks but no numbers. An arrow of three steps and one of four, one after the other, lead as far as one arrow of seven steps."
      caption="A piece of a ruler that has no numbers and no end on either side. No mark is the zero. Three steps and then four are seven, wherever one sets out."
    >
      <rect className="soft edge" x={6} y={96} width={W - 12} height={48} />
      <path className="l" d={Array.from({ length: 13 }, (_, n) => path([[x(n), 96], [x(n), 118]])).join("")} />
      <Arrow className="l wide" from={[x(2), 82]} to={[x(5), 82]} />
      <Arrow className="l wide" from={[x(5), 82]} to={[x(9), 82]} />
      <Arrow className="a wide" from={[x(2), 42]} to={[x(9), 42]} />
      <text x={x(3.5)} y={72} textAnchor="middle">3</text>
      <text x={x(7)} y={72} textAnchor="middle">4</text>
      <text className="ta" x={x(5.5)} y={32} textAnchor="middle">7</text>
    </Plate>
  );
}

export function FalseDay() {
  const days: [string, number][] = [["27 Feb", 58], ["28 Feb", 59], ["29 Feb", 60], ["1 Mar", 61], ["2 Mar", 62]];
  const x = (n: number) => 15 + n * 90;
  return (
    <Plate
      height={150}
      says="Excel’s days 58 to 62 of the year 1900. Day 60 is called 29 February, which did not exist. From 28 February to 1 March Excel counts two days instead of one."
      caption="Excel’s days around the one that never was. From 28 February to 1 March 1900 it counts two days, and there was only one."
    >
      {days.map(([name, n], i) => (
        <g key={n}>
          <rect className={n === 60 ? "a dash" : "q"} x={x(i) + 3} y={6} width={84} height={70} />
          <text className="big" x={x(i) + 45} y={38} textAnchor="middle">{n}</text>
          <text className={n === 60 ? "ta" : "tq"} x={x(i) + 45} y={63} textAnchor="middle">{name}</text>
          {n === 60 && <path className="a wide" d={path([[x(i) + 14, 68], [x(i) + 76, 14]])} />}
        </g>
      ))}
      <Arrow from={[x(1) + 45, 100]} to={[x(3) + 45, 100]} />
      <text className="ta" x={x(2) + 45} y={128} textAnchor="middle">61 − 59 = 2</text>
    </Plate>
  );
}

export function Bridge() {
  // One unit of height for each centimetre.
  const rows: [string, number][] = [["not corrected", 27], ["corrected", 0], ["corrected the wrong way", 54]];
  return (
    <Plate
      height={366}
      says="Three bridges from two banks. Without a correction the halves would miss each other by 27 centimetres, with the right one they meet, and with the wrong sign they would miss by 54."
      caption="How far the halves would miss each other, much exaggerated: by 27 centimetres, not at all, and by 54."
    >
      {rows.map(([label, gap], n) => {
        const y = [54, 160, 292][n];
        return (
          <g key={label}>
            <path className="fq" d={`M0 ${y + 5}H92L112 ${y + 46}H0ZM${W} ${y + 5}H${W - 92}L${W - 112} ${y + 46}H${W}ZM${W - 92} ${y - gap}h12V${y + 6}h-12Z`} />
            <path className="water" d={`M108 ${y + 38}q11 -6 22 0t22 0t22 0t22 0t22 0t22 0t22 0t22 0t22 0t22 0t22 0t22 0`} />
            <path className="l thick" d={path([[70, y], [gap ? 234 : 240, y]])} />
            <path className="a thick" d={path([[gap ? 246 : 240, y - gap], [W - 70, y - gap]])} />
            {gap > 0 && <path className="q" d={path([[240, y], [240, y - gap]])} />}
            {gap > 0 && <text x={228} y={y - gap / 2 + 1} textAnchor="end">{gap} cm</text>}
            <text className="tq" x={240} y={y + 64} textAnchor="middle">{label}</text>
          </g>
        );
      })}
    </Plate>
  );
}
