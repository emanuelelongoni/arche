<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Analytic philosophy

A hedge: many stems, cut short again and again by objections, and denser for it.

## Saying and meaning

What the words of a sentence do, and what the world has to be like for it to be true.

<a id="absent"></a>

### What does a sentence say about something that is not there?

There is no agreed answer, and it can be said exactly where the answers part. "The present king of France is bald" can be false, because it claims that there is such a king. It can be neither true nor false, because the question does not arise. One can agree on something that takes the place of the king. Or one looks at what a speaker has in mind. Each answer keeps something and gives something up, and what it gives up can be proved. Which of them describes English is a question about people, which has been put to people, and is still open.

*What belongs here.* A reading belongs if it follows one answer to the end, in the words of those who gave it, and shows its price. The king of France is carried from the first page to the last. What proper names mean, and whether there are objects that do not exist, are inquiries of their own. The pages show the positions and do not decide between them.

1. **Is it false that the king of France is bald?** **Exists:** `dev.phil.absent.denial.two-ways-not-bald`. 1 atoms.
   - *Answer:* Russell said yes. He took "the" apart into three claims: there is one, there is no other, and it has the property. Then "the king of France is not bald" is two sentences. One says that there is exactly one king and that he is not bald, and it is false too. The other denies the whole, and it is true. The two agree exactly if there is one king and no other.
   - *Opening:* France has no king. Is the sentence "the present king of France is bald" true, false, or neither? And "the present king of France is not bald"? Write down both answers before you read on.
   - *Afterwards the reader can* write a sentence with "the" as three claims, and say of each situation whether it is true
   - *Afterwards the reader can* tell the two denials of such a sentence apart, in words and with quantifiers
   - *Afterwards the reader can* say what Russell argued against, and what his answer costs
   - *Needs* [What changes if "every" and "some" change places?](logic.md#sentences): The three claims are written with "for every" and "there is", and the two denials differ in the place of "not".
   - *Helped by* [What do "and", "or", "if" and "not" mean?](logic.md#sentences): That a sentence or its denial is true is the table for "not".
   - *Leads to* [Can a sentence be neither true nor false?](#absent): Russell called the sentence "plainly false". Is it? Strawson said that the question does not even arise, and later somebody asked thirty-three people.
   - *For the writer:* Sources read: Russell 1905, whole; Meinong 1904, p. 8 f., and 1907, p. 16; Frege, Grundgesetze I, § 11. The puzzle is Russell's second, with the wig. Mathematics gives the same two denials: "the real solution of x² = a is not positive".
2. **Can a sentence be neither true nor false?** **Exists:** `dev.phil.absent.gap.thirty-three-people`. 1 atoms.
   - *Answer:* Frege and Strawson thought so. A sentence and its denial can both require something, and if this is missing, neither is true. If both really require it, a sentence that is always true or false leaves no room for a requirement that can fail. Thirty-three people were asked about things that do not exist. Across eight sentences like "The king of France is bald", most answers were "false". For the corresponding sentences with "not" the answers were more mixed. The experiment bears on the theories, but each can make room for it.
   - *Opening:* Thirty-three people were given eight sentences like "The king of France is bald", each about something that does not exist. They could answer "true", "false" or "can't say". Which button was used most often across the eight?
   - *Afterwards the reader can* say what it is for a sentence to presuppose something, and prove that a sentence without gaps presupposes nothing that can fail
   - *Afterwards the reader can* read a table of answers, and say which prediction of which theory it touches
   - *Afterwards the reader can* give Strawson's reason and Russell's reply in their own words
   - *Needs* [Is it false that the king of France is bald?](#absent): The sentence, its two denials and Russell's answer are what the gap is compared with.
   - *Leads to* [What if we simply put something in its place?](#absent): What if we want every sentence to have one of the two ordinary truth values? Can we fill the empty place?
   - *For the writer:* The data are open: Abrusán and Szendrői 2013. Strawson 1950 is quoted through von Fintel 2004, since it was not found in the open. Do not say that the experiment refutes anybody.
3. **What if we simply put something in its place?** **Exists:** `dev.phil.absent.stand-in.root-of-one`. 1 atoms.
   - *Answer:* Then every sentence gets a value and one can calculate, and this is what Frege did in his own symbolic language and what proof assistants do when they say that 1/0 is 0. Where there is exactly one, nothing changes. Elsewhere the value can depend on the agreement, and it does so exactly if some elements have the property that is asserted and others lack it. So "the F is F" can fail. The condition does not disappear. It moves from the grammar into the theorems.
   - *Opening:* A computer that checks proofs is asked what one divided by nought is. It answers, without a complaint, 0.
   - *Afterwards the reader can* say which sentences about "the F" do not depend on the agreement
   - *Afterwards the reader can* find the place in a calculation at which the condition is needed after all
   - *Afterwards the reader can* explain why 1/0 = 0 contradicts no theorem of arithmetic
   - *Needs* [Is it false that the king of France is bald?](#absent): The stand-in is compared with Russell's reading.
   - *Helped by* [Can a sentence be neither true nor false?](#absent): The stand-in fills the gap that is described there.
   - *Leads to* [Can the wrong words point at the right person?](#absent): So far nobody was there. What if somebody is there, and the words do not fit?
   - *For the writer:* Frege, Grundgesetze I, § 11, lets the extension of the concept stand in, which agrees with what Russell reports. His warning about the definite article belongs on the page. Buzzard's list of questions and two objections to it are open.
4. **Can the wrong words point at the right person?** **Exists:** `dev.phil.absent.pointing.the-murderer`. 1 atoms.
   - *Answer:* They do it every day. Whether the sentence is then true is disputed. Donnellan distinguished two uses of a description. Kripke separated what the words mean from what a speaker means by them. Devitt holds that pointing with "the" is so regular that it belongs to the meaning, and Bach answers that a regular use need not be a meaning.
   - *Opening:* Smith has been murdered. In court a man behaves so strangely that somebody says "the murderer of Smith is insane". Later it turns out that this man did not do it. Was the sentence about him?
   - *Afterwards the reader can* tell the sentence about whoever fits from the sentence about a certain one, say when the two agree for every property, and otherwise find a property that separates them
   - *Afterwards the reader can* state the disagreement of Devitt and Bach so that both would accept it
   - *Afterwards the reader can* test an argument about meaning with a case of one's own
   - *Needs* [Is it false that the king of France is bald?](#absent): The sentence about whoever fits the words is the one that is taken apart there.
   - *Needs* [Can a sentence be neither true nor false?](#absent): An exercise asks what an account with gaps says about a new case, and what it costs.
   - *Needs* [What if we simply put something in its place?](#absent): The same exercise asks this about an agreed object.
   - *For the writer:* Donnellan 1966 and Kripke 1977 were not found in the open and are marked as read through others. Devitt and Bach 2007 were read whole.
