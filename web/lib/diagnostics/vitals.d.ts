// The same pinned implementation that next/web-vitals uses, without a second package.
// Only the value is consumed. In particular we never retain or forward entries or metric IDs.
declare module "next/dist/compiled/web-vitals" {
  type Observe = (report: (metric: { value: number }) => void, options: { reportAllChanges: boolean }) => void;
  export const onCLS: Observe, onINP: Observe, onLCP: Observe;
}
