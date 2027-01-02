import type { Place } from "../../lib/search/kinds";
export function reference(host: HTMLElement, route: string, signal: AbortSignal, browse: (route: string) => void, toggle: (p: Place) => void, planning: boolean):
  Promise<undefined | ((included: Set<string>, added: Set<string>) => void)>;
