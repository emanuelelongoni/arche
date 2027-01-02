import type { Place } from "../../lib/search/kinds";
import type { Step } from "../../lib/study/works";

export interface TextLink { title: string; href: string; kind: string }

export interface SavedPlan {
  mountTree(host: HTMLElement, signal: AbortSignal): Promise<void>;
  step: { id: string; subject?: string; aim?: string; number: number; total: number; previous?: TextLink; next?: TextLink } | null;
  goals: { title: string; rest: boolean; total: number; done: number }[];
  one: boolean;
  reading: { title: string; href: string; kind: string; minutes: number } | null;
}
export function resume(path?: string): Promise<SavedPlan | null>;

export function steps(): Promise<Step[]>;

export interface SearchJourney {
  included: Set<string>;
  courses: Place[];
  path(href: string): { preview: string; steps: number } | null;
  canAdd(place: Place): boolean;
  toggle(place: Place, remove: boolean): void;
}
export function searchJourney(): Promise<SearchJourney>;
/** The catalogue, fetched once for a page. */
export function library(progress?: (kilobytes: number) => void): Promise<unknown>;
