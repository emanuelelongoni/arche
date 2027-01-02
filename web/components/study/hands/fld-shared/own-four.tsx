import { Choose, Scrub, kept } from "../kit";
import { ROOTS, same, type Four } from "./four";

/** The reader's own number w + x√2 + y√3 + z√6 in one reading, in a sentence and with a few to begin with. */
export const ownFour = (first: Four) => kept<{ a: Four }>({ a: first });
export type OwnFour = ReturnType<typeof ownFour>;

export function PullFour({ own, max, given, before = "Your number is", children }: { own: OwnFour; max: number; given: { name: string; a: Four }[]; before?: string; children?: React.ReactNode }) {
  const { a } = own.use();
  return (
    <>
      <p>
        {before}{" "}
        <span className="four">
          {a.map((n, i) => (
            <span key={i}>
              {i > 0 && (n < 0 ? " − " : " + ")}
              <Scrub value={n} min={-max} max={max} label={i ? `How many ${ROOTS[i]}` : "The rational part"} show={(v) => (i ? Math.abs(v) : `${v < 0 ? "−" : ""}${Math.abs(v)}`)} on={(v) => own.set({ a: a.map((k, j) => (j === i ? v : k)) as Four })} />
              {ROOTS[i]}
            </span>
          ))}
        </span>
        . {children}
      </p>
      <Choose names={given.map((g) => g.name)} at={given.findIndex((g) => same(g.a, a))} on={(i) => own.set({ a: given[i].a })} label="A number to begin with" />
    </>
  );
}
