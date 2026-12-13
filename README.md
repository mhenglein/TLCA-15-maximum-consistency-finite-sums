# TLCA 15 · Maximum consistency with finite sums

[Read the main paper](paper/maximum.pdf) · [LaTeX](paper/maximum.tex) ·
[Lean proof](formal/P15/Characterization.lean) · [Reproduce](#reproduce)

**Question.** [Alex Simpson](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
asks whether every consistent typed congruence containing β and closed
under type substitution lies inside βη.

**Status.** Lean proves `AtomCase` in all contexts. We have a
[candidate proof of `FixedReflection`](paper/finite-traces.pdf),
the last step for the unrestricted claim. Lean checks sections 1–10.
Section 11 still needs a compatible trace from an accepting diagram.
[Gabriel Scherer's Corollary 6](https://arxiv.org/pdf/1610.01213v3)
would imply it. Our [audit](paper/separation-audit.pdf) challenges two
steps of the published argument. Neither example refutes the conclusion.

**What we proved.** Agreement in all finite interpretations is the
greatest such congruence. Lean also proves that maximum and maximality
of βη are equivalent here. We have constructive separation algorithms
for restricted terms and an example requiring arbitrarily large models.

**Atom case rule.** If a βη equation follows both after adding an X and
after adding a function from X to 0, it already holds in the original
context. We prove this by cancelling a fresh Boolean predicate k.
From `k s = k t` in βη we can recover `s = t`, even for open sums and
higher-order functions. See [paper 4](paper/support-reduction.pdf),
its [LaTeX](paper/support-reduction.tex) and the [Lean proof](formal/P15/Discharge.lean).

**New in [paper 5](paper/finite-traces.pdf)** · [LaTeX](paper/finite-traces.tex)

Lean proves that a list of required Boolean replies can occur in a
finite model exactly when it has a compatible [trace](formal/P15/Traces.lean).
The proof [builds a single model](formal/P15/Realization.lean) even
when calls repeat and nest. The [exact remaining implication](formal/P15/TraceCriterion.lean)
asks whether βη can refute the path whenever no trace exists.

A [diagram](formal/P15/KeyTower.lean) assigns one bit per possible
Boolean call at a given depth. Lean checks three further steps.

- A single term can [represent any assignment of tables](formal/P15/Representation.lean)
  on these diagrams when the variables cover the names and the types are simple.
- In a simple context, agreement of ranked long forms on all diagrams
  [implies βη equality](formal/P15/GuardReflection.lean). Each path has
  a βη refutation or an accepting diagram.
- [One finite diagram](formal/P15/Network.lean) realizes every allowed
  extension by a fresh name, up to a chosen size bound. This works
  [at lower ranks and under binders](formal/P15/Extensions.lean).

The [remaining implication](formal/P15/Accepting.lean) asks for an
accepting trace in the second case. We prove that a trace gives an
accepting diagram. The reverse direction remains open.

[`FixedReflection`](formal/P15/Fixed.lean)
asks for finite completeness when each atom in the context or result
already has a term or a refutation. This is equivalent to the path
question in simple contexts with a term of the atom.

## Working papers

| Read the PDF | Editable source |
| --- | --- |
| [1. Which maximum follows from separation?](paper/maximum.pdf) | [LaTeX](paper/maximum.tex) |
| [2. Two tests of the proposed separation proof](paper/separation-audit.pdf) | [LaTeX](paper/separation-audit.tex) |
| [3. Constructive separation with empty types](paper/constructive.pdf) | [LaTeX](paper/constructive.tex) |
| [4. Proving the atom case rule](paper/support-reduction.pdf) | [LaTeX](paper/support-reduction.tex) |
| [5. Finite traces for higher-order calls](paper/finite-traces.pdf) | [LaTeX](paper/finite-traces.tex) |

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

The [paper build](scripts/build-paper.py) uses only the five LaTeX sources
and [local style](paper/tlca15.sty). It compares every PDF byte for byte.
Omit `--check` to update the PDFs. Use `--cached` offline after the first build.
Each article is standalone. To compile just the main paper, put
`maximum.tex` and `tlca15.sty` together and run `tectonic --untrusted -Z deterministic-mode maximum.tex`
in that directory. The references are in the article. Use the script
above to reproduce the published timestamps and file hashes.

[Proof guide and research status](STATE.md) · [Problem](research/problem.md) ·
[Sources and search limits](sources/README.md) · [Reviews](reviews/2026-12-13.md)

Codex wrote the Lean code and papers. Two AI reviewers checked the mathematics
and Lean scope. There has been no external peer review or claim of priority.
