# Better proofs of what is already proved

Written by Opus 5.6 on 25 December 2026. On the same day the owner ruled that the programme is permanent: "once a week, permanently […], in a ever-evolving process". Its records are in [records/](records/). Nobody has reviewed it independently.

## The question

Take a theorem that is proved. Is there a proof that is simpler, or that shows better why the theorem is true? How are its proofs related to each other?

Mathematics has rarely rewarded this work, because a theorem once proved is finished. A library is in another position. It proves each theorem to somebody who meets it for the first time, so a better proof is worth as much to it as a new theorem. The question is old: Hilbert considered it for his list of problems, as a twenty-fourth, and left it out ([Thiele 2003](https://www.maa.org/sites/default/files/pdf/news_old/Thiele.pdf)).

## What the owner asked to look at

- **Proofs by cases** which may have "a single, unified reason".
- **Some proofs by contradiction.**
- **Tailor-made proofs**, "where much feels tailor-made and is not part of a theory or identifiable as a technique".
- **Other proofs that only use tricks**, of kinds nobody has listed yet. Finding such kinds is part of the work.
- **From simple to hard.** Techniques found in fairly simple proofs may throw light on hard ones. The two crowns are the classification of the finite simple groups and the four colour theorem. No run promises anything about them. But every run asks how far up its idea reaches, and says where it stops.

## What counts as a result

"More illuminating" is a judgment, and no number replaces it. To keep the judgment honest, a run must be able to name what the reader gains. So far there are five kinds of gain, and a run claims one or more of them, or none:

1. **A reason in place of a check.** A count or a list of cases is replaced by an argument that also explains an exception. *Trial: why the symmetric group on 6 letters is the only one with extra automorphisms.*
2. **More for the same work.** The proof already proves a stronger theorem, which its wording hides. *Trial: the proof of Sylow's first theorem counts all subgroups of prime power order.*
3. **Why it cannot be simpler.** Some step is shown to be unavoidable, in a sense that is stated and proved. *Trial: no proof of the theorem of Steiner and Lehmus can do without positive lengths.*
4. **Where the theorem ends.** The proof shows which hypothesis carries the weight, so that one sees where the statement stops being true. *Trial: Pick's theorem and dimension three.*
5. **An idea that climbs.** The reason found in a simple proof also carries a harder theorem, and is written down as a technique. *First run: moving a pair of points.*

**Left alone** is a result too: the recorded proof was compared with others and is as good as any found. The record says what was tried.

A shorter proof is not by itself a better one. A run gives the length and the requirements of both proofs, but does not argue from them alone. Under R17 of the vision the older proof stays beside the new one.

## One run

A run is **about an hour of work by Opus 5.6**, the owner's measure of 25 December 2026. It takes as many theorems from the queue as fit into the hour, one after the other, and ends with a record, whether or not it found anything. A theorem that needs longer goes on in the next run. The steps below are for one theorem.

1. **Read** every recorded proof. If it uses induction or treats cases one after the other, ask what one sees if all steps are taken at once, or what all cases but one have in common. If the theorem has two conditions, ask what the first one gives alone. For each, write in one sentence what makes it work, and mark the step that a reader would accept without seeing why.
2. **Look for a better proof** before searching the literature, and note what was tried.
3. **Search the literature**, and give the finding one of two names. *Known*: a source has the idea; open it, link it, and say if only an excerpt could be read. In the trial, excerpts alone made two of the four look less known than they are. *Not found*: say where the search looked. A run never writes "new". Only a person who knows the field can say that, and even *not found* is a reason to ask one.
4. **Write it down** in the form of the library: a proof and a comparison, as draft atoms. The Lean certificate comes from Astra's batches, so the pull request stays open until the proof is certified and reviewed. Test what can be tested by computer before writing. If the argument has a gap, the proof stays in the record and does not become an atom. If it covers only a part of the theorem, the entry stays in the queue, and its question says what is missing.
5. **Say how the proofs are related**, in the comparison. Which step do they share? What does each need that the others do not? How far does each one reach? Check what is said about the older proofs against their text, because most faults found so far were there. Then one verdict: *the same proof in other words*, *the same plan with a different middle*, or *a different idea*.
6. **Say how far it reaches.** Which harder theorems in the library use the same reason, or could? Where does it stop? The answer is for every reader of the theorem, so it is the last part of the comparison, with the heading "How far it reaches" and the id `reach`. "Where it stops" may follow it as a part of its own. The theorem's page on the site shows these parts openly as a section, while the rest of the comparison is folded under "How they differ". If the idea occurs in two proofs, make it a technique, so that the next proof can name it.
7. **Close the entry** and name the comparison under `reach`, add the entries that the work has suggested, and open a pull request.
8. **Say what the programme learned**, in the record. If a rule here turned out badly, change it in the same pull request and say why. This is how the process evolves.

It runs in one Opus 5.6 session and starts no subagents. Until 25 December 2026 they wrote the certificates.

## The queue

The queue is [queue.yaml](queue.yaml). An entry is a theorem with one precise question. It gets in when somebody has read the proof and seen one of these signs:

- `unexplained-exception`: the theorem has an exception, and the proof checks it without saying why it is there;
- `several-cases`: the proof distinguishes cases, or does nearly the same thing several times;
- `by-contradiction`: the proof refutes the opposite, and one does not see what makes the theorem true;
- `tailor-made`: the main step was made for this theorem and belongs to no theory or named technique;
- `technical-middle`: a step has nothing visible to do with the statement;
- `unrelated-proofs`: several proofs are recorded, and nobody has said how they are related;
- `towards-a-crown`: a small relative of one of the two crowns, where one can see what the hard theorem adds.

A new kind of unilluminating proof gets a new sign, here and in `tests/test_proof_queue.py`.

`python3 tools/proof_queue.py` prints the queue in order. The weight of a theorem is the number of words in its shortest proof times the square root of one more than the number of atoms that require it. So a long proof that much rests on comes first. A run begins with the first entry that has one of the signs the owner named, and does not take three theorems with the same sign in a row. The run says so if it chooses differently, and why. With `--candidates` the tool lists the heaviest theorems in the whole library, as a place to look for entries. Many of these are long because the statement has many parts, so the list needs a reader. The owner can put any theorem first by saying so.

## Who checks

| What | Who |
|---|---|
| The proof is correct | Lean, for the statement in the certificate's scope; then the independent review, in batches |
| The idea is known or not | the run, with links; for *not found*, a person who knows the field |
| The proof is better | a reader. The owner samples, and a proof that they do not find better stays as one more proof and loses its claim |

## How it runs

Once a week, without an end. More frequent runs may come later, if the owner wants them and the usage allows it.

- **When three runs in a row find nothing**, the next run does not take an entry. It reads the records, changes the signs or the method, and says what it changed.
- **Every fourth run** looks back in the same way at its beginning, and also names one kind of unilluminating proof that is not yet among the signs, with an example from the library.
- **The owner's word goes first.** An entry the owner names is taken next. A proof that the owner does not find better stays as one more proof, and the record says so.
- **When the queue has fewer than five entries**, a run adds some from `--candidates` and from the library's proofs by cases.

## What the first trial taught

Four theorems gave four gains, but they were picked by hand as promising. Expect less from a queue. Nothing found was new: for each of the four a source has the idea, in two cases with nearly the same argument. The gain was for the library, in one case a theorem it had proved without noticing.

Two questions came out of it:

- Frobenius's theorem says that for a divisor $d$ of the order of a finite group, the number of solutions of $x^d=e$ is a multiple of $d$. For subgroups of prime power order, comparing with a cyclic group was enough. Is there a proof of Frobenius's theorem in the same spirit? There is: [David Speyer](https://sbseminar.wordpress.com/2015/09/05/a-counting-argument-for-frobenius-theorem/) lets the group act on its subsets with $d$ elements, and the arithmetic that is left is a count of necklaces, that is, of subsets of cyclic groups. The post suspects that a shorter proof is hidden in it. The theorem is not in the library. Adding it with this proof is a natural first item.
- Comparing with a case where the answer is known, when the unknown part depends only on size, may be a technique that deserves an atom of its own. One use is not enough to say.
