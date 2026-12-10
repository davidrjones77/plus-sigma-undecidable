# Working on this repository

This repository contains two results, fully proved in Lean 4 with Mathlib: the DPRM theorem with the
unsolvability of Hilbert's tenth problem (`PlusSigmaH10/DPRM.lean`), and the undecidability of
equations in + and σ (`PSH10.single_undecidable` for single equations, `PSH10.flat_undecidable` for
systems, and the theorems listed in `PlusSigmaH10.lean`). Read
`README.md` and `docs/proof.md` first.

## Rules

- No `sorry`, no new `axiom`, no `native_decide`. Before every push, run `lake build` and
  `lake env lean CheckAxioms.lean`; every line must end with `[propext, Classical.choice, Quot.sound]`.
  Add each new main theorem to `CheckAxioms.lean` and raise the count in the CI workflow.
- Never weaken or change the statement of an existing main theorem. Strengthen by adding new theorems.
- Keep proved, checked and observed apart, in code comments and prose: "proved (Lean)", "proved
  (paper)", "checked" (computation, never proof), "observed". Numerical agreement is never a proof.
- Do not claim novelty without a dated literature search, and date every such claim.
- Keep `README.md`'s "What is not claimed" section true. Update it when a gap is closed.
- Work on a branch and open a pull request; do not push to `main` directly. The GitHub workflow must
  pass before merging.
- Claude may merge its own pull requests into `main` once the GitHub workflow has passed on the
  pull request's latest commit (Dave, 10 December 2026). Use a merge commit, not a force push.
- Cite exact theorem names when describing results.

## Owner

David R. Jones works from an Android phone and cannot run Lean builds there. Keep summaries short and
lead with the result. End each session by stating the best next step, with the model and effort level
best suited to it.

## Building

`lake exe cache get` (Mathlib's prebuilt files), then `lake build`. Lean 4.28.0 and Mathlib `v4.28.0`
are pinned. In a Claude Code cloud environment, `scripts/cloud-setup.sh` installs the toolchain; the
environment must be able to reach GitHub and Mathlib's cache server.
