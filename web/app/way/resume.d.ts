export interface SavedPlan {
  goals: { title: string; rest: boolean; total: number; done: number }[];
  one: boolean;
  reading: { title: string; href: string; minutes: number } | null;
  entry: { title: string; href: string } | null;
}
export function resume(): Promise<SavedPlan | null>;
