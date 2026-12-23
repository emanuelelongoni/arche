# The prompts for cloud sessions

Setting up the environment comes first: section 1 of [the guide](cloud.md). Then start one session for each lane, on the model Opus 5.6, in the repository `emanuelelongoni/arche` with the base branch `claude/inquiry-uniform-fibres`. The sessions of different lanes can run at the same time. If a session ends, start a new one with the same prompt and the same lane: it goes on where the old one stopped.

## davidelongoni70: lanes d1 to d9

Replace `d1` in the first line by the lane.

> Lane: cloud-d1. Repository emanuelelongoni/arche, base branch claude/inquiry-uniform-fibres.
>
> Read docs/commissions/atoms-2026-12/cloud.md on that branch and follow it. Work through the open tickets with my lane's label, in the order of their issue numbers, one branch and one draft pull request for each. Skip a ticket that already has a pull request. Continue one that has a claim and a branch but no pull request.
>
> You are Opus 5.6. You write the mathematics yourself. Opus 5.6 subagents write the Lean certificates, as many at a time as the machine carries (`tools/lean_slot.sh`, see section 5 of `cloud.md`). Do not call Codex or GPT-6.3 Astra, and do not use a smaller Claude model. If a request on some topic is refused, leave that ticket, note it there, and go on.
>
> Prepare Lean first with `bash tools/cloud_lean.sh`. If a network host is refused, tell me its name at once.
>
> Before you attach a certificate, compare its main theorem with the text of the atom. A certificate that proves less than the atom says is not attached. Commit and push after each finished piece. Merge nothing, and leave every atom a draft.
>
> When a pull request is open, comment on its ticket and go on to the next one without asking me. When the lane is empty, report for each ticket: the pull request, atoms written, proofs certified, and what is open.

## emanuelelongoni: lanes e1 to e3

The same prompt, with `cloud-e1`, `cloud-e2` or `cloud-e3` in the first line.

## From a terminal

In a checkout of the repository that is on the branch `claude/inquiry-uniform-fibres`, `claude --cloud "<the prompt>"` starts a session.
