# The last check before publication

The former manual workflow could publish all of main. It is retired. Use the [release procedure](README.md) to assemble the selection, including its independent comparison. Only the owner can approve publication. A receipt records that decision. It cannot grant it.

## Trust boundary

Use a separate publishing checkout at a trusted, reviewed version of the tools. Fetch the candidate as Git objects. Never check it out, install it, or run its scripts there. Run the website checks in a disposable checkout without publishing credentials. The signing key belongs to a separate release attester who verifies the owner’s decision and the build evidence. Neither workers nor the publishing process get the signing key. Keep all evidence private.

In the publishing checkout enable the reviewed hooks with `git config core.hooksPath .githooks` and install the Python dependencies for the release tools. Install a separately verified public key in the publisher’s `~/.config/arche/release_signers`, with one OpenSSH allowed-signers line beginning `arche-release namespaces="arche-online-v1" ssh-ed25519`, followed by the public key data. The file and hook must be controlled by the publisher, outside the candidate's control. No keys are included here.

**A local hook is a guard against mistakes.** Other clients can bypass it. Before relying on enforcement, restrict updates to online to one protected publishing identity, disallow deletion and force pushes, restrict Vercel production access, and run this check in the publisher's trusted environment. Protect changes to the verifier, workflows and signer policy separately. Rehearse normal and emergency releases in a disposable repository first. Merging this change configures none of those provider settings.

## Private evidence

Create a directory outside the checkout with the following files. The attester checks each input independently.

- `approval` contains the exact Desk handoff or the owner's explicit approval of the website selection.
- `checks` is JSON with full `candidate` and `tree` IDs and booleans `install`, `build`, `pages` and, for Desk, `log_dry_run`. Each must be true. Preserve source logs with it. These are signed attestations. The verifier never runs candidate code to regenerate them.
- Only for early publication, `early_request` contains the owner's separate explicit instruction. A Desk handoff is never sufficient for this exception.
- `receipt.json` follows the example below. Replace every placeholder. Use full 40-character object IDs and 64-character lowercase SHA-256 digests of the exact evidence bytes. Use a sorted list of every deleted path. Pin the tree from the independently approved assembly. Never take the candidate as its own selection. Confirm the production alias's live commit independently of Git.

```json
{
  "repository": "emanuelelongoni/arche",
  "ref": "refs/heads/online",
  "selection": "desk",
  "live": "<remote online commit>",
  "production": "<observed Vercel production commit>",
  "candidate": "<checked single-parent release commit>",
  "approved_tree": "<independent selection tree>",
  "remove": [],
  "approval": "<digest of approval>",
  "checks": "<digest of checks>",
  "timing": "nightly",
  "rome_minute": "2026-12-30T22:00+0100"
}
```

For a web-only selection set `selection` to `web`, add `feature` as an array of the original base and tip IDs, and `resolved` as a map from jointly edited paths to approved blob IDs (or `{}`). For Desk, text and group approvals are checked again. A by-hand group mismatch is held for a fresh matching approval. For an explicit early release set `timing` to `explicit` and add `early_request` with that file's digest. Pin the calendar date and Rome offset, including summer time. The gate accepts only the signed minute. A missed window requires a new attestation consistent with the owner's instructions.

On the separate attesting machine sign the final bytes with OpenSSH:

```sh
ssh-keygen -Y sign -f "$RELEASE_KEY" -n arche-online-v1 receipt.json
```

Transfer the directory and detached `receipt.json.sig` to the publisher. Set `ARCHE_RELEASE_RECEIPT` to that directory. Run the read-only verification in the trusted checkout at the authorized time:

```sh
python3 tools/release_gate.py "$LIVE" "$CANDIDATE"
```

A successful result names the candidate, parent, tree and receipt digest. This command never publishes. Immediately before a separately authorized promotion recheck Vercel, require the remote tip to equal the signed parent and allow only a single fast-forward update of online. The hook checks the actual pair advertised by Git. Never retry a timeout blindly. Check the remote ref and served deployment first. Record the deployment ID, served commit and receipt digest privately, then follow the release log procedure. For rollback, assemble and test a new forward commit restoring the previous approved files. Check database compatibility and obtain approval for the rollback.
