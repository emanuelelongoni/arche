export type SubjectId =
  | "mathematics"
  | "physics"
  | "chemistry"
  | "history"
  | "literature"
  | "philosophy"
  | "theology";

export interface SubjectKey {
  color: string;
  soft: string;
  label: string;
}

export const SUBJECT_KEYS: Record<SubjectId, SubjectKey> = {
  mathematics: { color: "var(--k-math)", soft: "var(--k-math-soft)", label: "Mathematics" },
  physics: { color: "var(--k-physics)", soft: "var(--k-physics-soft)", label: "Physics" },
  chemistry: { color: "var(--k-chemistry)", soft: "var(--k-chemistry-soft)", label: "Chemistry" },
  history: { color: "var(--k-history)", soft: "var(--k-history-soft)", label: "History" },
  literature: { color: "var(--k-literature)", soft: "var(--k-literature-soft)", label: "Literature" },
  philosophy: { color: "var(--k-philosophy)", soft: "var(--k-philosophy-soft)", label: "Philosophy" },
  theology: { color: "var(--k-theology)", soft: "var(--k-theology-soft)", label: "Theology" },
};
