# How a cloud session works on a ticket

For Claude Code sessions in the cloud, on tickets with a label `cloud-…`. The owner ruled on 23 December 2026 that in these sessions **Opus 5.6 writes the mathematics and Opus 5.6 subagents write the Lean**. Where a skill or `AGENTS.md` says that a cloud session leaves the evidence to the reviewer, or that GPT-6.3 Astra writes the certificates, this page replaces it for these tickets. Do not call Codex, and do not use a smaller model for prose or for Lean.

There are three kinds of ticket:

| Code | Work |
|---|---|
| X.., U.. | Write a family of atoms and certify it |
| C.. | Certify a family that is already written |
| F.. | Finish proofs that an earlier run could not certify |

## 1. The environment, once for each account

At claude.ai/code, create an environment for this repository.

- **Network access**: Limited, with "Allow package managers" on, and these allowed domains: `cache.mathlib.org`, `release.lean-lang.org`, `releases.lean-lang.org`.
- **Setup script**:

```sh
if [ -f arche/tools/cloud_lean.sh ]; then
  (cd arche && bash tools/cloud_lean.sh) || true
fi
```

It runs in the checkout that the session is given, so it needs no public download: a script that fetches from raw.githubusercontent.com fails once the repository is private, and new sessions then start without Lean.

The base branch was `claude/iteration-1-map` until its pull request 798 was merged on 23 December 2026. An environment whose script still names that branch must be changed, and a pull request that was opened against it gets the new base `claude/inquiry-uniform-fibres`.

## 2. Lanes

A label such as `cloud-d3` is a lane: a list of tickets for one session at a time. The session takes the open tickets of its lane in the order of their issue numbers. A ticket is taken if its comments hold a claim and its branch exists on `origin`: then continue that branch if it has no pull request, and go to the next ticket if it has one. After a ticket, go on to the next without asking.

## 3. Start

```sh
git fetch origin && git checkout -B claude/issue-<number>-<slug> origin/claude/inquiry-uniform-fibres
bash tools/cloud_lean.sh        # quick when the environment is cached, otherwise some minutes: run it in the background
export PATH="$HOME/.elan/bin:$PATH"
```

If the app gave the session a branch with a generated name, keep one branch for each ticket all the same, unless pushing it is refused. The script has not yet run in a cloud session: the first session that uses it says on its ticket whether it worked, and may repair it in its pull request. The way that is known to work, from our CI, is: install elan, then `cd lean && lake exe cache get`. If the script fails, read its last line. A refused host must be allowed in the environment, which only the owner of the account can do: say which host, write the prose in the meantime, and leave the certificates open on the ticket.

`gh issue` and `gh pr` may be refused in the cloud because they use GraphQL. The REST form works:

```sh
gh api "repos/emanuelelongoni/arche/issues?labels=cloud-d3&state=open&per_page=100&sort=created&direction=asc" --jq '.[]|"\(.number) \(.title)"'
gh api repos/emanuelelongoni/arche/issues/<number>/comments -f body="…"
gh api repos/emanuelelongoni/arche/pulls -f title="…" -f head=<branch> -f base=claude/inquiry-uniform-fibres -F draft=true -F body=@build/pr.md
```

Claim the ticket with a comment: model with version, branch, scope. Commit and push after every finished piece, at least once an hour: the machine is thrown away when it is idle, and `build/` is never saved.

The first call of `tools/lean_search.py` builds an index of the libraries (about 1 GB on disk). It needs no network. If your branch is older than the base branch, merge `origin/claude/inquiry-uniform-fibres` and run the script again: the versions of the libraries may have changed.

## 4. Write the mathematics (X and U)

Read [the commission's guide](README.md), [the contract](../../../library/CONTRACT.md) and the skill [write-group-atoms](../../../.claude/skills/write-group-atoms/SKILL.md). Two families show the prose and the size we want: the clusters `lin-systems` and `top-dynamics`. Then:

1. Search the catalogue for each item, in several wordings (`grep -ril "…" library/atoms`, `python3 tools/show_atom.py <id>`). "Check held" in the ticket means that the item may exist. Cite what exists.
2. Write the family yourself, in the main session, as one bundle `build/bundles/<ticket>.txt`. `python3 tools/atom_bundle.py --help` describes the form. Between 14 and 22 atoms is usual. Leave an item out, and say so on the pull request, if you cannot prove it in full for a learner. Never write "it can be shown" for a step of the proof.
3. `python3 tools/atom_bundle.py check build/bundles/<ticket>.txt` until it prints 0 problems, then `write`, then `python3 tools/validate_atoms.py`. Commit and push the prose before any Lean.

Points that went wrong before:

- The first sentence of each `*Step n.*` is recorded as the result of the step. It must be a full assertion with its hypotheses, not a plan and not the assumption of a contradiction.
- The empty, zero and degenerate cases are stated or excluded. So are the case $p=2$, the case of the constant function and the case of equality.
- A letter means one thing in an atom.
- Every atom that a step uses is in `need:`, with a reason that says what it is used for. The same reason stands on three atoms at most. A statement does not cite its own proof.
- No "above", "below", "the previous atom": an atom is read alone.
- Two proofs of a statement must be different arguments, not one argument in two notations.
- Plain sentences, no praise of the result, no remarks about how the text was made.
- A cited fact is one the reader can find: another atom, or a named theorem that the text says is quoted without proof.

## 5. Certify

Start as many Opus subagents as the machine carries: there is no fixed number. What costs memory is a running Lean process (several gigabytes with Mathlib), not a subagent. So every Lean command goes through `tools/lean_slot.sh`, which lets a command wait until a core and enough memory are free. With four cores and sixteen gigabytes, begin with about six subagents. Start fewer if they mostly wait, and more if cores stay idle. Give each five to eight proofs that belong together, the names of its files, and the brief in the next section word for word, with its last paragraph filled in. Subagents write files and nothing else. The main session commits.

When a subagent is done, **read the main theorem of each certificate next to the atom** and ask: are these the hypotheses and all the parts of the statement, is the proof the one in the prose, and is a missing step hidden in a hypothesis? Then:

```sh
python3 tools/lean_accept.py build/lean-lists/<list>.txt --attach <ticket>
python3 tools/validate_atoms.py
git add -A lean/Arche/Lessons library && git commit && git push
```

The tool builds the files, looks for `sorry` and its relatives, asks Lean for the axioms, writes the certificates into the atoms, and adds the imports to `lean/Arche/Lessons/Index/<ticket>.lean`. That file exists already and `Lessons.lean` imports it, so do not change `Lessons.lean`.

If a subagent found a defect in the text, correct the text, and check that the certificate still says what the new text says. For an X or U family, correct the bundle and write it again with `--force`; certificates that are attached stay.

A proof that cannot be finished stays without certificate. Do not attach a part of a proof, a weaker statement or a theorem with the difficulty among its hypotheses. Leave the finished lemmas in the file, without `sorry`, and write on the ticket what is missing. Two serious attempts are enough; then go on.

## 6. The brief for a Lean subagent

> You certify proofs in Lean 4 with the pinned Mathlib, TauCeti and Hex. Another writer wrote the atoms named at the end. Work in the current checkout. Read `library/CONTRACT.md` for the form of an atom.
>
> **Read the mathematics first.** Open every atom named. Check hypotheses, conclusions, edge cases and each step. Do not edit the atoms; report defects.
>
> **Then certify every proof, witness, solution and example named.**
> - One file for each connected group, about 100 to 300 lines, in the folder named at the end. Prefer narrow imports, such as `Mathlib.GroupTheory.Sylow` with `Mathlib.Tactic`, to `import Mathlib`: they halve the memory. The namespace is the path of the file: `Arche.Lessons.<Folder>.<File>`. A doc comment on each main theorem names the atom ID it certifies.
> - The same route. The Lean proof follows the steps of the prose: one lemma or `have` for each step, in the same order, with the same construction. Do not close the goal with Mathlib's own version of the theorem or with a stronger theorem that contains it. Mathlib may be used for what the prose cites or takes as known. Two atoms that prove one statement need two different Lean proofs.
> - The same statement. The hypotheses and the conclusion of the prose, every part, no extra assumption. Never put an unproved input of the proof into the hypotheses. If a part is not formalised, say which.
> - No `sorry`, `admit`, new `axiom`, `native_decide`, and no `maxHeartbeats` above 800000.
> - Compile with `cd lean && ../tools/lean_slot.sh lake env lean Arche/Lessons/<path>.lean`, one Lean process at a time. Put `../tools/lean_slot.sh` before every other command that starts Lean or `lake build` too: other subagents share the machine, and it waits until there is room. Do not run `lake update` or a full `lake build`. Before each proof run `python3 tools/lean_search.py --scout <atom id>`, and look for single lemmas with `python3 tools/lean_search.py <words>`: it covers Mathlib, TauCeti, Hex, Foundation and Archē's own files.
> - If Mathlib lacks a definition or a lemma, look in TauCeti, Hex and Foundation (logic). `docs/agents/lean-libraries.md` says what they hold, what they may be used for, and how to compile a single module with `python3 tools/lean_library.py <module>`. A file that imports Hex is compiled with `lake lean <file>`, not `lake env lean <file>`. If the lemma is already proved in another file under `lean/Arche/Lessons`, import that file, unless it is the statement to be certified. An auxiliary lemma that two of your files need goes into `Shared.lean` of the folder. Do not copy proofs from file to file. They are used like Mathlib: for what the prose cites or takes as known, never for the statement itself.
> - Run `#print axioms` on each main theorem once, and remove the command afterwards.
>
> **Write the list** at the path named at the end, one line for each certified atom:
> `atom id | lean/Arche/Lessons/….lean | Full.Declaration.Name | scope`
> The scope is one or two sentences for a mathematician: what is formalised, how it follows the prose, what differs or is not formalised. An atom with an unfinished part is not on the list.
>
> **Limits.** Create or edit only files in the Lean folder named and in `build/`. No git commands that write.
>
> **Report**, at most 60 lines: `DEFECT | atom | what is wrong | what would settle it`; `UNCERTIFIED | atom | which lemma is missing`; the files with the exit code of the last compile and the result of the axioms check.
>
> **This job.** Lean folder: … List: … Atoms: … Files: … Notes from the ticket: …

## 7. The pull request

One for each ticket, as a draft, against `claude/inquiry-uniform-fibres`. The commits name the model with its version ("Opus 5.6"), and the pull request says "Lean by Opus 5.6 subagents, checked by the Opus 5.6 session that wrote the text", if that is what happened. Put first what a reviewer should look at: items left out or changed, statements corrected, proofs without certificate. Then the table of `python3 tools/validate_atoms.py --report` for your clusters, the output of `python3 tools/lint_atom_edits.py --base origin/claude/inquiry-uniform-fibres`, and the number of atoms, proofs and certificates.

- Atoms stay `draft`. Nobody merges but the owner, and nothing here counts as an independent review: that is a separate session.
- Change only the files of your ticket. If another cluster has a mistake, write it under "Noticed, not changed".
- If `claude/inquiry-uniform-fibres` moved, merge it into your branch. Do not rebase and do not force a push. On a conflict in a count file, run `python3 tools/atom_bundle.py inventory <cluster>`.
- The repository is public. No personal details, no home-directory paths, nothing about accounts or limits.

Comment on the ticket when the pull request is open, with its number and what is left. Leave the ticket open for the owner.
