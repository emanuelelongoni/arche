# Better proofs of what is already proved

Written by Opus 5.6 on 25 December 2026, at the owner's request. The first trial has been carried out ([its record](records/2026-12-25-first-trial.md)). The owner has not ruled on the programme, nobody has reviewed it independently, and nothing is scheduled.

## The question

Take a theorem that is proved. Is there a proof that is simpler, or that shows better why the theorem is true? How are its proofs related to each other?

Mathematics has rarely rewarded this work, because a theorem once proved is finished. A library is in another position. It proves each theorem to somebody who meets it for the first time, so a better proof is worth as much to it as a new theorem. The question is old: Hilbert considered it for his list of problems, as a twenty-fourth, and left it out ([Thiele 2003](https://www.maa.org/sites/default/files/pdf/news_old/Thiele.pdf)).

## What counts as a result

"More illuminating" is a judgment, and no number replaces it. To keep the judgment honest, a run must be able to name what the reader gains. The first trial produced four kinds of gain, and a run claims one of them or none:

1. **A reason in place of a check.** A count or a list of cases is replaced by an argument that also explains an exception. *Trial: why the symmetric group on 6 letters is the only one with extra automorphisms.*
2. **More for the same work.** The proof already proves a stronger theorem, which its wording hides. *Trial: the proof of Sylow's first theorem counts all subgroups of prime power order.*
3. **Why it cannot be simpler.** Some step is shown to be unavoidable, in a sense that is stated and proved. *Trial: no proof of the theorem of Steiner and Lehmus can do without positive lengths.*
4. **Where the theorem ends.** The proof shows which hypothesis carries the weight, so that one sees where the statement stops being true. *Trial: Pick's theorem and dimension three.*

**Left alone** is a result too: the recorded proof was compared with others and is as good as any found. The record says what was tried.

A shorter proof is not by itself a better one. A run gives the length and the requirements of both proofs, but does not argue from them alone. Under R17 of the vision the older proof stays beside the new one.

## One run

A run takes one theorem from the queue and ends with a record, whether or not it found anything.

1. **Read** every recorded proof. For each, write in one sentence what makes it work, and mark the step that a reader would accept without seeing why.
2. **Look for a better proof** before searching the literature, and note what was tried.
3. **Search the literature**, and give the finding one of two names. *Known*: a source has the idea; open it, link it, and say if only an excerpt could be read. In the trial, excerpts alone made two of the four look less known than they are. *Not found*: say where the search looked. A run never writes "new". Only a person who knows the field can say that, and even *not found* is a reason to ask one.
4. **Write it down** in the form of the library: a proof, with its Lean certificate, and a comparison. If no certificate is possible yet, the proof stays in the record and does not become an atom.
5. **Say how the proofs are related**, in the comparison. Which step do they share? What does each need that the others do not? How far does each one reach? Then one verdict: *the same proof in other words*, *the same plan with a different middle*, or *a different idea*.
6. **Close the entry** in the queue, add entries the work has suggested, and open a pull request.

It uses one Opus 5.6 session. It starts a subagent only for a Lean certificate, as the repository's rules require.

## The queue

The queue is [queue.yaml](queue.yaml). An entry is a theorem with one precise question. It gets in when somebody has read the proof and seen one of four signs:

- `unexplained-exception`: the theorem has an exception, and the proof checks it without saying why it is there;
- `several-cases`: the proof does nearly the same thing several times;
- `technical-middle`: a step has nothing visible to do with the statement;
- `unrelated-proofs`: several proofs are recorded, and nobody has said how they are related.

`python3 tools/proof_queue.py` prints the queue in order. The weight of a theorem is the number of words in its shortest proof times the square root of one more than the number of atoms that require it. So a long proof that much rests on comes first. With `--candidates` the tool lists the heaviest theorems in the whole library, as a place to look for entries. Many of these are long because the statement has many parts, so the list needs a reader. The owner can put any theorem first by saying so.

## Who checks

| What | Who |
|---|---|
| The proof is correct | Lean, for the statement in the certificate's scope; then the independent review, in batches |
| The idea is known or not | the run, with links; for *not found*, a person who knows the field |
| The proof is better | a reader. The owner samples, and a proof that they do not find better stays as one more proof and loses its claim |

## How it runs, and when it stops

It fits the weekly run proposed for permanent programmes ([pull request 1538](https://github.com/emanuelelongoni/arche/pull/1538)), shared with the programme on the shape of the platform, the two taking turns. Whether that happens is the owner's decision, asked there and not here.

- **After the shared trial** the owner reads this programme's records. If no proof in them seems better to the owner than the one it stands beside, the programme ends.
- **It pauses by itself** when three runs in a row leave the theorem alone. The signs are then a bad guide, and choosing better ones comes before any further run.
- **It never runs out by design.** When the queue is empty, the next run reads candidates and adds entries, and does nothing else.

## What the first trial says about the programme

Four theorems gave four gains, but they were picked by hand as promising. Expect less from a queue. Nothing found was new: for each of the four a source has the idea, in two cases with nearly the same argument. The gain was for the library, in one case a theorem it had proved without noticing.

Two questions came out of it:

- Frobenius's theorem says that for a divisor $d$ of the order of a finite group, the number of solutions of $x^d=e$ is a multiple of $d$. For subgroups of prime power order, comparing with a cyclic group was enough. Is there a proof of Frobenius's theorem in the same spirit? There is: [David Speyer](https://sbseminar.wordpress.com/2015/09/05/a-counting-argument-for-frobenius-theorem/) lets the group act on its subsets with $d$ elements, and the arithmetic that is left is a count of necklaces, that is, of subsets of cyclic groups. The post suspects that a shorter proof is hidden in it. The theorem is not in the library. Adding it with this proof is a natural first item.
- Comparing with a case where the answer is known, when the unknown part depends only on size, may be a technique that deserves an atom of its own. One use is not enough to say.
