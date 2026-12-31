// What a false claim claims, read out of its text.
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
