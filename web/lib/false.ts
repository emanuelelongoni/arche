// The false claims of the library: what each of them says, and how it comes from a theorem. Server only.
// Which claim is the converse of which theorem, or a theorem with an assumption changed, stands in library/false-claims.yaml.
import { parse } from "yaml";
import { inline } from "./render";
import { hasAtom, loadAtom, readText } from "./repo";

const PIECE = String.raw`(?:\[\[[^\]]*\]\]|\$[^$]*\$|[^.$[])`;
/** "This is [[…]] with the hypothesis … dropped." The label beside the claim says it already. */
const ORIGIN = new RegExp(String.raw`\s*(?:This is|This drops|It is (?:part\b|statement\b|the\b|(?=\[\[)))${PIECE}*\[\[[^\]]*\]\]${PIECE}*\.(?=\s|$)`, "g");
const LEAD = /^(?:\*{1,2})?(?:The false claim|The claim is that|It is claimed that|The claim|Claim \(refuted\)|False claim|False statement|Refuted claim|The following(?: claim| assertion| converse| implication)? is false|False(?=[.:]))(?:\s*\((?:\$[^$]*\$|[^)$])*\))?[.:]?(?:\*{1,2})?[.:]?\s*/;
/** A paragraph after the claim begins with a word or two of its own, or explains. */
const AFTER = /\n\s*\n\*{1,2}[A-Z][\s\S]*$|\s+\*{1,2}(?:Why|What|Where|Witness|When|The step|No smaller)\b[\s\S]*$/;

const unquote = (s: string) => {
  const m = /^["“]([^"“”]+)["”][.,]?\s*(?:\([\s\S]*\)\.?)?$/.exec(s);
  return m ? m[1] : s;
};

/** What a false claim claims, as Markdown and as a sentence of its own, without the words that call it false. */
export function claimOf(body: string): string {
  let s = body.trim();
  const bold = /^\*\*(?:False|Refuted)(?: claim| statement)?\s*:\s*([\s\S]+?)\*\*/.exec(s);
  if (bold) s = bold[1].trim();
  else {
    for (let i = 0; i < 2; i++) s = s.replace(LEAD, "");
    s = s.replace(AFTER, "").replace(/\s*The following assertion is false\./, "").trim();
    // The whole claim may stand in italics, which would turn the words around a formula upright.
    s = s.replace(/^\*([^*]+)\*(?:\s*\([^)]*\)\.?)?$/, "$1");
  }
  s = unquote(unquote(s.replace(ORIGIN, "").trim()).replace(ORIGIN, "").trim());
  s = s.replace(/^["“]?[a-z]/, (c) => c.toUpperCase());
  return /[.?!:]["”]?$|\$\$$/.test(s) ? s : `${s}.`;
}

/** The words for a claim that were written by hand, where there are any. */
export const byHand = (id: string): string | undefined => (turned(), words[id]);

/** The same by the name of its entry: in words written by hand where there are any. */
export const claimText = (id: string): string => byHand(id) ?? claimOf(loadAtom(id)?.body ?? "");

const noLinks = (html: string) => html.replace(/<\/?a\b[^>]*>/g, "");
const said = new Map<string, string>();
/** The same as HTML without links, for a place that is a link. */
export function claimHtml(id: string): string {
  let h = said.get(id);
  if (h === undefined) said.set(id, (h = noLinks(inline(claimText(id)))));
  return h;
}

export interface Turn {
  claim: string;
  /** Whether it is the converse; otherwise an assumption is missing or exchanged. */
  converse: boolean;
  /** What was changed, as Markdown: "without finiteness". */
  change: string;
}
/** The words for a claim that were written by hand. */
let words: Record<string, string> = {};
type Written = Record<string, Partial<Record<"converse" | "without", Record<string, string | null>>>>;

let pairs: Map<string, Turn[]> | undefined;
/** The theorems with the false claims that come from them, converses first. */
export function turned(): Map<string, Turn[]> {
  if (pairs) return pairs;
  pairs = new Map();
  const { said: byHand, ...written } = parse(readText("library", "false-claims.yaml")) as Written & { said: Record<string, string> };
  words = byHand;
  for (const [theorem, t] of Object.entries(written as Written)) {
    if (!hasAtom(theorem)) continue;
    const of = (x: Record<string, string | null> | undefined, converse: boolean): Turn[] => Object.entries(x ?? {}).flatMap(([claim, change]) => (hasAtom(claim) ? [{ claim, converse, change: change ?? "" }] : []));
    const l = [...of(t.converse, true), ...of(t.without, false)];
    if (l.length) pairs.set(theorem, l);
  }
  return pairs;
}
export const turnsOf = (theorem: string): Turn[] => turned().get(theorem) ?? [];

/** The theorems from which a claim comes. */
export const cameFrom = (claim: string): { theorem: string; turn: Turn }[] => [...turned()].flatMap(([theorem, l]) => l.flatMap((turn) => (turn.claim === claim ? [{ theorem, turn }] : [])));

/** "The converse", "Without finiteness", "The converse, for proper subgroups only": as HTML. */
export const turnName = ({ converse, change }: Turn): string => inline(converse ? `The converse${change ? `, ${change}` : ""}` : change[0].toUpperCase() + change.slice(1));
