# Libraries for certificates: Archē, TauCeti, Hex, Foundation and others

The owner ruled on 23 December 2026 that verification may use TauCeti and Hex beside Mathlib, on this machine and in the cloud. Foundation was added on the same day. All are pinned in `lean/lakefile.toml`. Bump them only together with Mathlib and the toolchain. On 28 December 2026 the owner allowed every other library as well, once it is checked that it does not cheat: "Another library" below.

- **[TauCeti](https://github.com/TauCetiProject/TauCeti)** is a very large library on top of Mathlib, written by AI and checked by Lean. It has definitions and lemmas that Mathlib lacks, for example knot diagrams, the representations of $\mathrm{SU}(2)$, and Specht modules.
- **[Hex](https://github.com/leanprover/hex)** is verified computer algebra. It turns a finite computation into a proof.
- **[Foundation](https://github.com/FormalizedFormalLogic/Foundation)** is a library of mathematical logic: Gödel's theorems, arithmetic, propositional and provability logic, models of set theory. Use it for families on logic and foundations. Its files on the syntax of arithmetic take many minutes to compile, so import the smallest module that holds the lemma.

## Search before you prove

```sh
python3 tools/lean_search.py doubly stochastic permutation          # best matches in each library
python3 tools/lean_search.py --scout lin.inequalities.trace.proof   # certificates of the atoms it uses, and hits for each step
```

The search works without the network and covers Archē's own files too. The first call builds an index, which takes less than a minute on a laptop. It compares words, so try several wordings and the way Mathlib would name the lemma. In a file, `exact?` searches by the type of the goal. Read what you find: a hit may be the very theorem that you have to prove, and then it may not close the goal.

## Share lemmas, do not copy them

- A lemma that Archē has already proved is imported from its file. The scout lists the certificates of the atoms that a proof uses.
- An auxiliary lemma that two files of a folder need goes into `Shared.lean` of that folder, and both import it.
- What is shared are definitions and auxiliary steps. Two proofs of one statement keep two different Lean proofs.
- `python3 tools/lean_repeats.py <file>` lists proofs that stand elsewhere word for word. `tools/lean_accept.py` points them out too.

## What they may be used for

The rule is the one for Mathlib. A certificate follows the route of the atom. A library theorem may supply what the prose cites or takes as known. It never closes the goal if it is the statement itself, or a stronger theorem that contains it. A proof that leans on a TauCeti definition says so in the scope, and the definition is read first: it must mean what the atom means. Use Hex for a step that the prose settles by a computation, not to replace an argument.

## Another library

A Lean file can claim a theorem that it never proved: by an axiom, by code that puts a theorem past the kernel (`#print axioms` says nothing then), or by a definition that does not mean what its name says. Take a library in when a certificate needs it, not in advance.

1. **Read what you want from it**: the statement, every definition in it, the licence, and whether the repository says that something is missing.
2. **Pin it** in `lean/lakefile.toml` at a full commit, run `lake update <name>` in `lean/`, and look at the difference of `lake-manifest.json`: Mathlib, its dependencies and the toolchain stay as they are. The library then compiles against our Mathlib, or it does not.
3. **Compile the one module you need** with `python3 tools/lean_library.py <module>`. Compiling runs code of the library, so the tool does it without network, tokens or home folder where bubblewrap is installed (`tools/cloud_lean.sh` installs it).
4. **State the theorem in our own words**, in a file that imports only Mathlib and ours, and prove it from the library's theorem in a second file. Then the statement cannot depend on what the library redefines.
5. `python3 tools/lean_accept.py <list>` does the rest by itself: a certificate that leans on an outside library is exported with all that it rests on and checked again from nothing by every kernel that comes with Lean, and definitions of the library in the statement are listed. Read these and name them in the scope. `python3 tools/lean_outside.py --all` checks every such certificate that is attached.
6. Say in the pull request which library came in, at which commit, and what you read. The rule under "What they may be used for" holds: a library theorem that is the statement itself does not make a certificate for the proof in the atom. For a claim on a page that cites the theorem without proving it, it does; the scope names the library.

### A proof that compiles only with its own Mathlib

Such a proof cannot be imported, but it can be judged as it stands, and then a page or an atom may cite it.

1. Clone the project at a full commit into a folder outside this repository, with its own toolchain and its pinned Mathlib (`lake exe cache get`). Copy the modules that the theorem needs, no more, and compile them without network, tokens or home folder; `fenced` in `tools/lean_library.py` shows the bubblewrap command.
2. You need a module that states the theorem and nothing else, with `sorry`, and imports only Mathlib. Good projects ship one for the comparator. Read it: every definition in it, every hypothesis, what it does not say. If there is none, write it.
3. `python3 tools/lean_elsewhere.py <folder> <configuration> --source <address with the commit>` compares the two statements, looks for axioms and checks the whole proof from nothing with every kernel. The kernel lean4lean cannot read a Lean older than 4.37; the five others must accept then.
4. If all accept, the statement is kept in `library/evidence/outside-lean/<Name>.lean`, with the address, the versions, the day and the kernels. Cite that file like a certificate: `status: certified`, `path:` the file, `declaration:` the full name, and a `scope` that names the project and says in words what is proved. Commit the file with the text that cites it.

It certifies a statement that our text quotes. Where an atom gives a proof of its own, that proof still needs its own certificate.

Big projects do not fit: the proof of the Poincaré conjecture in `frenzymath/PoincareConjecture` has three million lines, and its authors report 45 GB of memory for the check alone. A page may say then that the proof exists, who checked it and that we have not.

## Axioms

**No part of a proof is assumed.** That is the point of the rule, as the owner put it on 23 December 2026: a hard step is never turned into an axiom, or into a hypothesis of the theorem. The rule takes no side in the foundations of mathematics.

- For ordinary mathematics the check allows `propext`, `Classical.choice` and `Quot.sound`. `native_decide` stays excluded, because it replaces the proof by trust in the compiler.
- **Where an axiom is the subject** (the axiom of choice, determinacy, large cardinals, univalence), the atom names the theory in which it is proved, and the certificate has the same assumptions. In Lean it is best to state the axiom as a hypothesis, or to prove a theorem about a formal theory. A proof of an equivalence with choice must not use `Classical.choice` on the way: `#print axioms` shows that.
- An axiom beyond the three must be named in the atom and in the scope, and is accepted by name: `tools/lean_accept.py <list> --axiom <Name>`.
- Lean identifies all proofs of one equality, so univalence for its own equality is contradictory. Univalent mathematics needs a separate identity type in Lean, or another proof assistant. The owner has not chosen one yet. Leave such a certificate open.

## How to import a module

1. Search the sources: `grep -rnE "theorem .*trefoil" lean/.lake/packages/TauCeti/TauCeti`. `tools/lean_search.py` does this better. For Hex read `lean/.lake/packages/Hex…/README.md`.
2. Mathlib comes compiled, the others do not. Compile the one module you need, from the root of the repository:
   ```sh
   python3 tools/lean_library.py --count TauCeti.KnotTheory.PDCode.Trefoil    # how many files that means
   python3 tools/lean_library.py TauCeti.KnotTheory.PDCode.Trefoil
   ```
   The tool lets one build run at a time and refuses very large ones. A module that does not compile against our Mathlib is left alone.
3. Import that module by its name. Never import `TauCeti`, which is empty, and avoid `Hex`, which pulls in everything.

Look in Mathlib first: every import from the others costs each fresh cloud machine a compilation.

## Tactics and theorems of Hex worth knowing

Tested on 23 December 2026 with Hex v0.16.0. Each uses only the three standard axioms.

| Tactic | Module | Proves, for example |
|---|---|---|
| `rcf` | `HexRCF` | a polynomial inequality over the reals: `∀ x : ℝ, 0 < x → x ^ 2 + 1 ≥ 2 * x` |
| `primality` | `HexPrimalityTheory` | `Nat.Prime 2147483647` |
| `irreducibility` | `HexBerlekampZassenhausTheory` | `Irreducible (X ^ 4 + 8 * X + 12 : ℤ[X])` |
| `real_root_count` | `HexRealRootsTheory.RealRootCount` | the number of real roots of a rational polynomial |
| `inverse` | `HexRowReduceTheory` | the inverse of a rational matrix |
| `graph_iso` | `HexGraphIsoTheory` | an isomorphism of two finite graphs |

Compile a file that uses Hex with `lake lean <file>`. With `lake env lean <file>`, several of these tactics stop with "Could not find native implementation", because the compiled code of Hex is not loaded.

Such a tactic certifies a finite computation inside a proof. It does not replace an argument that the atom gives in words.
