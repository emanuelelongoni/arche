// Lamps whose buttons send states to states, and rules that say which button does the work of two.

/** What a button makes of each state. */
export type Button = number[];

/**
 * What still keeps two buttons from obeying "the first press wins", where a second press changes nothing:
 * a state x and presses f, g so that g still changes something after f, or that the two buttons do the same.
 */
export function quiz(buttons: Button[]): { x: number; f: number; g: number } | "same" | null {
  const all = buttons.map((_, i) => i);
  // First the presses of two different buttons, since those are what the quiz is about.
  for (const twice of [false, true])
    for (const x of buttons[0].keys()) for (const f of all) for (const g of all) if ((f === g) === twice && buttons[g][buttons[f][x]] !== buttons[f][x]) return { x, f, g };
  return buttons[0].every((y, x) => y === buttons[1][x]) ? "same" : null;
}

/** For three buttons 0, 1, 2: the entry 3g + f names the button that does the work of first f, then g. */
export type Rule = number[];
export const DARK = 3;
/** The lamp that the rule builds: its states are the buttons and the dark, and a state is what has been done so far. */
export const press = (rule: Rule, g: number, state: number) => (state === DARK ? g : rule[3 * g + state]);
/** Three presses, f first, in which the last two cannot be replaced by the button that the rule names for them. */
export const fails = (rule: Rule, [f, g, h]: number[]) => press(rule, h, press(rule, g, f)) !== press(rule, press(rule, h, g), f);
export const TRIPLES = Array.from({ length: 27 }, (_, k) => [Math.floor(k / 9), Math.floor(k / 3) % 3, k % 3]);
export const failing = (rule: Rule) => TRIPLES.filter((t) => fails(rule, t));
/** Rock 0, paper 1, scissors 2: the winner of each two. */
export const GAME: Rule = [0, 1, 0, 1, 1, 2, 0, 2, 2];
export const changed = (rule: Rule) => rule.filter((v, i) => v !== GAME[i]).length;
