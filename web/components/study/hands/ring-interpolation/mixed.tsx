/** So many thirds, as a whole number and a fraction. */
export function Mixed3({ n }: { n: number }) {
  const [size, left] = [Math.abs(n), Math.abs(n) % 3];
  const whole = (size - left) / 3;
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {n < 0 && "−"}
      {(whole > 0 || !left) && whole}
      {left > 0 && (
        <span className="fr">
          <sup>{left}</sup>⁄<sub>3</sub>
        </span>
      )}
    </span>
  );
}
