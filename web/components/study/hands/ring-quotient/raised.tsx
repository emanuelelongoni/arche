const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";

/** Words with powers. The reading font has the raised digits 1, 2 and 3 only, so if another one occurs all are set as raised numbers. */
export default function Raised({ children }: { children: string }) {
  if (!/[⁰⁴-⁹]/.test(children)) return children;
  return children.split(/([⁰¹²³⁴-⁹]+)/).map((s, i) => (i % 2 ? <sup key={i}>{[...s].map((d) => UP.indexOf(d)).join("")}</sup> : s));
}
