# Brief for a subagent writing the Lean certificate of a check

Give this file, the check's YAML and one existing certificate from the same development to the subagent. One check per subagent run; at most four runs at once on this machine.

## The task

Write `lean/Arche/Developments/<Name>/CheckNN.lean` certifying the check at `library/developments/<id>/checks/check-NN.yaml`, and add its import to `lean/Arche/Developments.lean`.

The certificate states that the keyed answer is correct and, for a `choice`, `blanks` or `match`, that each other option is wrong. It states the check's own claim: the same objects, the same generality, nothing easier. Where the question is about every group, the theorem quantifies over every group; a small instance refutes a wrong option and proves nothing general.

## Rules

- No `sorry`, no `native_decide`, no new axioms. `decide` is fine on small finite types.
- Follow the conventions of the neighbouring certificates for $S_3$ and other small groups (`Equiv.Perm (Fin 3)`, `c[0, 1]` notation, how subgroups are built). Read one before writing.
- Search Mathlib for a name before using it: `grep -rn "theorem <name>\|lemma <name>" lean/.lake/packages/mathlib/Mathlib | head`. Unknown identifiers were the largest single cause of failed compiles.
- Compile only your file: `cd lean && lake env lean Arche/Developments/<Name>/CheckNN.lean`. It must exit 0 with no warnings about `sorry`. Do not run `lake exe cache get` or a full `lake build`.
- The shell is zsh on macOS. Edit files with the edit tool, not `sed -i` (which needs `sed -i ''` here, and a failed edit leaves you compiling the old file). Quote any `rev:path` argument to git.
- Touch no file but your certificate and the import list.

## Report

The theorem statement as it compiles, in full; the output of `#print axioms` for it; the `scope` sentence for the check's `lean` field, saying in plain words what is proved and anything the check asks that the theorem does not cover; and how many compile runs it took.

The writer then reads the statement against the check. A certificate that proves something easier than the check is not accepted, however green.
