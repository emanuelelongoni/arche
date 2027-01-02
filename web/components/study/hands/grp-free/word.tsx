/** A word as one writes it: italic letters, with −1 for an inverse. Equal neighbours are put together as a power. */
export function Word({ w, powers = false }: { w: string; powers?: boolean }) {
  if (!w) return <i>ε</i>;
  const runs = powers ? w.match(/(.)\1*/g)! : [...w];
  return (
    <>
      {runs.map((r, i) => {
        const n = (r[0] === r[0].toLowerCase() ? 1 : -1) * r.length;
        return (
          <span key={i} className="word__letter">
            <i>{r[0].toLowerCase()}</i>
            {n !== 1 && <sup>{n < 0 ? `−${-n}` : n}</sup>}
          </span>
        );
      })}
    </>
  );
}
