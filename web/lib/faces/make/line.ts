import { inline, plainText } from "../../render";
import { loadAtom } from "../../repo";
import type { Line } from "../data";

export const PROOF = "nt.primes.infinite.proof-product-plus-one";

/** One proof from its first word to its last, without paragraphs, after the theorem that it proves. */
export function line() {
  const proof = loadAtom(PROOF);
  const theorem = proof?.proves ? loadAtom(proof.proves) : null;
  const argument = /\*The argument\*\s*([\s\S]*?\$\\blacksquare\$)/.exec(proof?.body ?? "")?.[1];
  if (!proof || !theorem || !argument) return { line: null };
  const out: Line = {
    theorem: { id: theorem.id, title: plainText(theorem.title ?? "") },
    proof: { id: proof.id, title: plainText(proof.title ?? "") },
    // An entry is cited by its title, which stands within the sentence.
    html: inline(argument.replace(/\s*\n\s*/g, " ")).replace(/<a [^>]*>.*?<\/a>/g, "“$&”"),
  };
  return { line: out };
}
