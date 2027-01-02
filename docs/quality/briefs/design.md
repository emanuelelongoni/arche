# Brief: the design

You design a text from nothing, as if no version of it existed. You write no line of it. A lift by editing makes each sentence better and keeps the conception, and a good conception is what the best texts have and the others lack.

One session leads. It gives the work to fresh subagents that do not know of each other, and chooses. What follows is for the leader.

**1. What is the best that exists?** One subagent looks for the best expositions of this mathematics, in papers, lecture notes, books, answers, films and interactive pages. It opens them, and describes nothing from memory. For the four to six best it says how they open, which idea carries them, and where they beat ours. It also says which of our facts are out of date.

**2. Three designs, from three angles.** Each of three subagents reads the present text, if there is one, and what readers held against it. Then it puts the text away. It thinks about the mathematics before the page, and computes examples. Good angles are:

- *One idea.* Which single thought gives all the results of the text, and something more at the end?
- *Eye and hand.* What can one draw, build, calculate or try without any theory, so that the theorem is felt before it is said? And where does one get stuck in it?
- *The edge.* What is true, what can be proved, what lies between, and how does a student come to stand there?

Take another angle if the subject asks for it. **An angle says where to begin to think, and not what the page looks like.** The form comes last, from the mathematics, by the three steps and the test in [README.md](../README.md#each-text-finds-its-narrative-in-its-own-mathematics). Each design says in one sentence why its idea needs its form. Each designer gets the place of the text (`python3 tools/quality.py place <id>`): what every reader has read before, and what later readings take from it. The page may use the first and must deliver the second. Designers do not get our reference texts to read, since these would give them their device instead of their standard. Each design has at most 700 words: the opening, the sentence for a friend, the turning points with what the reader finds alone at each, the proofs in short and complete, what returns changed, what one moves, the end, what stays of the old text and what goes, and a proof or a source for each claim.

**3. Choose one, and do not add them up.** Ask of each:

- Take its frame away. Is a step of the argument lost? Would the same frame fit another theorem? A design that fails here can still have the best idea: keep the idea, and look for its own form.
- Do the main results live on one object, or only in one file?
- Is the proof the one that explains, or the one that everybody gives? A correct standard proof goes if another one shows more.
- Does the first argument come back later and give more than it was made for?
- What does the reader find that even somebody who knows the theorem did not know?

Test the central argument yourself before anything is built on it: derive it, and let a small program look for a counterexample. Then give the chosen design to the one who writes, as a recommendation that may be overruled with reasons. Name the best things of the other two as candidates, and say that the page need not take them.

**Leave behind** nothing in the repository. Say in the pull request which design was followed and what was turned down.
