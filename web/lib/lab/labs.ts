/** The labs, in the order in which their place shows them. A lab has a page at /lab/<name>, and its bench may stand in readings too. */
export interface Lab {
  name: string;
  title: string;
  question: string;
  /** What the reader does there, in one sentence. */
  does: string;
  /** Readings in which the same bench stands. */
  readings: string[];
}
export const LABS: Lab[] = [
  {
    name: "spinning-book",
    title: "The book that turns over",
    question: "How long does a thrown book wait before it turns over?",
    does: "You spin a book about each of its three axes, time it, and predict a wait that nobody has measured.",
    readings: ["dev.ana.ode.stability.worse-before-better"],
  },
];
