export interface TextLink { title: string; href: string; kind: string }

export interface SavedPlan {
  mountTree(host: HTMLElement, signal: AbortSignal): Promise<void>;
  step: { id: string; subject?: string; aim?: string; number: number; total: number; previous?: TextLink; next?: TextLink } | null;
  goals: { title: string; rest: boolean; total: number; done: number }[];
  one: boolean;
  reading: { title: string; href: string; kind: string; minutes: number } | null;
  entry: { title: string; href: string } | null;
}
export function resume(path?: string): Promise<SavedPlan | null>;

export interface SearchJourney {
  included: Set<string>;
  toggle(place: import("../../lib/search/kinds").Place, remove: boolean): void;
}
export function searchJourney(): Promise<SearchJourney>;
