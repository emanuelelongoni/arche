export interface Part {
  label: string;
  text: string;
}
/** `arg` is what stands after the name of the block: the name of a piece or a task, a title, a stage. */
export type Block = { kind: "text"; text: string } | { kind: "h2"; text: string } | { kind: "piece" | "try" | "answer" | "law" | "read" | "ours" | "found"; arg: string; parts: Part[] };
export interface Text {
  title: string;
  question: string;
  design: string;
  needs: string;
  colour: string;
  form: string;
  chapters: { title: string; ask: string; body: string }[];
}
export function parse(source: string): Text;
export function blocks(body: string): Block[];
