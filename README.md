# Tennenbaum's theorem

No countable nonstandard model of Peano arithmetic is recursive: if `(ℕ, ⊕, ⊗, <_M, n₀, n₁)` is a structure for the language `{0, 1, +, ×, <}` with `⊕`, `⊗` and `<_M` computable and it is isomorphic to a model of PA, then that model is the standard one. PA is Kaye's axiomatisation (the fifteen axioms of PA⁻ plus induction for every first-order formula with parameters), built with Mathlib's `FirstOrder.Language`.

**Source:** Wikipedia, "Tennenbaum's theorem"; Kaye, *Models of Peano Arithmetic* (1991), Ch. 11; Tennenbaum (1959).
**Status:** verified, Tier 3.

## What is checked

`Theorems/TennenbaumTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The proof is built from scratch, with no MRDP theorem and no arithmetised Kleene T-predicate. Every `Nat.Primrec'` function is representable in a model of PA by a formula using Gödel β-sequences, and the representing relation is functional in every model, by induction. Overspill then lets the model code the sets of first halting stages of two programs. The two sets are recursively inseparable (diagonal program). If the model were recursive, a total search using division with remainder in the model would decode a code that separates them, a contradiction. The work is split over `Df` (definability calculus), `Arith`/`Num` (a model of PA is a discretely ordered semiring), `Repr`, `Tenn`, `Insep` and `Final`. The proof is of `B.Statement` (hand-built syntax) and is transported to `A.Statement` by the locked equivalence.

Main Mathlib lemmas: `Nat.beta`, `Nat.unbeta`, `Nat.Partrec.Code.evaln`, `Nat.Partrec.Code.evaln_complete`, `Nat.Partrec.Code.evaln_sound`, `Nat.Partrec.Code.exists_code`, `Nat.Primrec'.prim_iff₂`, `Partrec.rfind`, `ComputablePred.computable_iff`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
