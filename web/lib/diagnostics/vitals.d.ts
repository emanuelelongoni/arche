// The same pinned implementation that next/web-vitals uses, without a second package.
// Only the value is used, and what was touched, for the name of its style. No entry or id is kept or sent.
declare module "next/dist/compiled/web-vitals" {
  export interface Seen {
    value: number;
    entries: { target?: Element | null }[];
  }
  type Observe = (report: (metric: Seen) => void, options?: { reportAllChanges: boolean }) => void;
  export const onCLS: Observe, onINP: Observe, onLCP: Observe, onTTFB: Observe;
}
