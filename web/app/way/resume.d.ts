export interface TextLink { title: string; href: string }

export interface SavedPlan {
  mountTree(host: HTMLElement, signal: AbortSignal): Promise<void>;
  step: { id: string; aim?: string; number: number; total: number; previous?: TextLink; next?: TextLink } | null;
  goals: { title: string; rest: boolean; total: number; done: number }[];
  one: boolean;
  reading: { title: string; href: string; minutes: number } | null;
  entry: { title: string; href: string } | null;
}
export function resume(path?: string): Promise<SavedPlan | null>;
