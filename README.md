# TLCA 15 · Maximum consistency with finite sums

[Read the main paper](paper/maximum.pdf) · [LaTeX](paper/maximum.tex) ·
[Lean proof](formal/P15/Characterization.lean) · [Reproduce](#reproduce)

**Question.** [Alex Simpson](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
asks whether every consistent typed congruence containing β and closed
under type substitution lies inside βη.

**Status.** The unrestricted claim remains open in this development.
[Gabriel Scherer's Corollary 6](https://arxiv.org/pdf/1610.01213v3)
would imply it. Our [audit](paper/separation-audit.pdf) challenges two
steps of the published argument. Neither example refutes the conclusion.

**What we proved.** Agreement in all finite interpretations is the
greatest such congruence. Lean also proves that maximum and maximality
of βη are equivalent here. We have constructive separation algorithms
for restricted terms and an example requiring arbitrarily large models.

**Remaining gap.** [The exact reduction](formal/P15/Fixed.lean) leaves
two questions. Can we remove separate assumptions X and X → 0 from
proofs of the same equation (`AtomCase`)? When each relevant atom has a
witness or a refutation, does agreement at every common nonempty size
give βη equality (`FixedReflection`)?

## Working papers

| Read the PDF | Editable source |
| --- | --- |
| [1. Which maximum follows from separation?](paper/maximum.pdf) | [LaTeX](paper/maximum.tex) |
| [2. Two tests of the proposed separation proof](paper/separation-audit.pdf) | [LaTeX](paper/separation-audit.tex) |
| [3. Constructive separation with empty types](paper/constructive.pdf) | [LaTeX](paper/constructive.tex) |
| [4. Separating the two remaining questions](paper/support-reduction.pdf) | [LaTeX](paper/support-reduction.tex) |

## Reproduce

Use Python 3.9+, elan with [Lean 4.33.1](formal/lean-toolchain) and
Tectonic 0.17.0 with its default bundle v33. From the repository root run

```sh
python3 -B scripts/check.py
python3 -B scripts/build-paper.py --check
```

The [Lean checker](scripts/check.py) builds without external packages,
runs [examples](formal/Smoke.lean), checks [exact axiom sets](formal/audit.json)
and replays each proof with Lean's kernel, including a fresh replay.
See the [verification log](results/verification.txt).

The [paper build](scripts/build-paper.py) uses only the four LaTeX sources
and [local style](paper/tlca15.sty). It compares every PDF byte for byte.
Omit `--check` to update the PDFs. Use `--cached` offline after the first build.

[Proof guide and research status](STATE.md) · [Problem](research/problem.md) ·
[Sources and search limits](sources/README.md) · [Reviews](reviews/2026-12-13.md)

Codex wrote the Lean code and papers. Two AI reviewers checked the mathematics
and Lean scope. There has been no external peer review or claim of priority.
