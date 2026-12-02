import Mathlib

/-!
# Tennenbaum's theorem: statement B (Gauss, blind to A)

Source (issue TuriMath/tennenbaum-theorem#1, quoting Wikipedia "Tennenbaum's theorem", after Kaye 1991):

> A structure M in the language of PA is recursive if there are recursive functions ⊕ and ⊗ from ℕ × ℕ
> to ℕ, a recursive two-place relation <_M on ℕ, and distinguished constants n₀, n₁ such that
> (ℕ, ⊕, ⊗, <_M, n₀, n₁) ≅ M. […] Tennenbaum's theorem states that no countable nonstandard model of PA
> is recursive.

## Phrasing chosen (elementary)

Everything is built by hand, without Mathlib's model theory:
* the language {0, 1, +, ×, <} has its own `Term` and `Formula` types, variables indexed by `ℕ`;
* truth `Sat` is defined by recursion on formulas, `∀ xᵢ` updating the assignment at `i`;
* PA is the successor-free axiomatisation (successor of `x` is `x + 1`, `<` fixed by its defining axiom)
  plus the full first-order induction scheme with parameters, each axiom stated as "its universal
  closure is true in the structure".

The theorem is stated in contrapositive form, directly on the carrier `ℕ`, which is what a recursive
structure is by the quoted definition: *if* (ℕ, ⊕, ⊗, <_M, n₀, n₁) has computable ⊕, ⊗, <_M and is a
model of PA, *then* it is isomorphic to the standard model (i.e. it is not nonstandard).
Any recursive model M is isomorphic to such a structure on ℕ, and both "model of PA" and "standard" are
invariant under isomorphism, so this says exactly that no nonstandard model is recursive. Countability
is automatic (the carrier is ℕ), as the issue notes.

## Source → Lean, line by line

* "structure M in the language of PA"            → `Str M` (zero, one, add, mul, lt), language {0,1,+,×,<}
* "recursive functions ⊕ and ⊗ from ℕ × ℕ to ℕ"   → `add mul : ℕ → ℕ → ℕ` with `Computable₂ add`, `Computable₂ mul`
* "a recursive two-place relation <_M on ℕ"       → `lt : ℕ → ℕ → Prop` decided by some `f : ℕ → ℕ → Bool`, `Computable₂ f`
* "distinguished constants n₀, n₁"                → `n₀ n₁ : ℕ`, interpreting 0 and 1 (issue note)
* "(ℕ, ⊕, ⊗, <_M, n₀, n₁) ≅ M"                   → the structure `⟨n₀, n₁, add, mul, lt⟩ : Str ℕ` itself
* "model of PA"                                   → `IsModelPA` (axioms Q1–Q7 below + `InductionScheme`)
* "nonstandard"                                   → not `Nonempty (Iso M stdNat)`; `stdNat` = (ℕ, 0, 1, +, ×, <)
* "≅ (isomorphism)"                               → `Iso`: a bijection preserving 0, 1, +, × and < (both ways)
* "no … model … is recursive"                     → every recursive model of PA is isomorphic to `stdNat`
-/

namespace TuriMath.TennenbaumTheorem.B

/-- A structure for the language {0, 1, +, ×, <} of PA on the carrier `M`. -/
structure Str (M : Type) where
  zero : M
  one : M
  add : M → M → M
  mul : M → M → M
  lt : M → M → Prop

/-- Terms of the language of PA: variables `x₀, x₁, …`, the constants 0 and 1, `+` and `×`. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | one : Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- First-order formulas of the language of PA. The connectives `⊥`, `→`, `∀` are complete
(classically `¬φ = φ → ⊥`, `∃ = ¬∀¬`, etc.), so this is all of first-order logic. -/
inductive Formula : Type
  | eq : Term → Term → Formula
  | lt : Term → Term → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  /-- `all i φ` is `∀ xᵢ, φ`. -/
  | all : ℕ → Formula → Formula

variable {M : Type}

/-- Value of a term in `S` under the assignment `v` (variable `xᵢ ↦ v i`). -/
def Term.eval (S : Str M) (v : ℕ → M) : Term → M
  | .var i => v i
  | .zero => S.zero
  | .one => S.one
  | .add t s => S.add (t.eval S v) (s.eval S v)
  | .mul t s => S.mul (t.eval S v) (s.eval S v)

/-- Truth of a formula in `S` under the assignment `v`. -/
def Sat (S : Str M) : (ℕ → M) → Formula → Prop
  | v, .eq t s => t.eval S v = s.eval S v
  | v, .lt t s => S.lt (t.eval S v) (s.eval S v)
  | _, .falsum => False
  | v, .imp φ ψ => Sat S v φ → Sat S v ψ
  | v, .all i φ => ∀ a : M, Sat S (Function.update v i a) φ

/-- The induction scheme, one axiom for every formula `φ` and every variable `xᵢ`, with all other
variables as parameters:  `∀ params, (φ(0) ∧ ∀ xᵢ (φ(xᵢ) → φ(xᵢ + 1))) → ∀ xᵢ φ(xᵢ)`.
Its universal closure being true means: for every assignment `v` of the parameters, … -/
def InductionScheme (S : Str M) : Prop :=
  ∀ (φ : Formula) (i : ℕ) (v : ℕ → M),
    Sat S (Function.update v i S.zero) φ →
    (∀ a : M, Sat S (Function.update v i a) φ → Sat S (Function.update v i (S.add a S.one)) φ) →
    ∀ a : M, Sat S (Function.update v i a) φ

/-- `S` is a model of first-order Peano arithmetic (successor `x ↦ x + 1`, order by its defining axiom,
full first-order induction scheme with parameters). -/
def IsModelPA (S : Str M) : Prop :=
  -- Q1: x + 1 ≠ 0
  (∀ x, S.add x S.one ≠ S.zero) ∧
  -- Q2: x + 1 = y + 1 → x = y
  (∀ x y, S.add x S.one = S.add y S.one → x = y) ∧
  -- Q3: x + 0 = x
  (∀ x, S.add x S.zero = x) ∧
  -- Q4: x + (y + 1) = (x + y) + 1
  (∀ x y, S.add x (S.add y S.one) = S.add (S.add x y) S.one) ∧
  -- Q5: x × 0 = 0
  (∀ x, S.mul x S.zero = S.zero) ∧
  -- Q6: x × (y + 1) = x × y + x
  (∀ x y, S.mul x (S.add y S.one) = S.add (S.mul x y) x) ∧
  -- Q7: x < y ↔ ∃ z, x + (z + 1) = y
  (∀ x y, S.lt x y ↔ ∃ z, S.add x (S.add z S.one) = y) ∧
  -- induction scheme
  InductionScheme S

/-- The standard model (ℕ, 0, 1, +, ×, <). -/
def stdNat : Str ℕ := ⟨0, 1, (· + ·), (· * ·), (· < ·)⟩

/-- An isomorphism of structures: a bijection preserving 0, 1, +, × and < (in both directions). -/
structure Iso {N : Type} (S : Str M) (T : Str N) where
  toEquiv : M ≃ N
  map_zero : toEquiv S.zero = T.zero
  map_one : toEquiv S.one = T.one
  map_add : ∀ x y, toEquiv (S.add x y) = T.add (toEquiv x) (toEquiv y)
  map_mul : ∀ x y, toEquiv (S.mul x y) = T.mul (toEquiv x) (toEquiv y)
  map_lt : ∀ x y, S.lt x y ↔ T.lt (toEquiv x) (toEquiv y)

/-- **Tennenbaum's theorem.** Every recursive model of PA, i.e. every structure (ℕ, ⊕, ⊗, <_M, n₀, n₁)
with ⊕, ⊗, <_M computable that satisfies PA, is isomorphic to the standard model. Equivalently: no
(countable) nonstandard model of PA is recursive. -/
def Statement : Prop :=
  ∀ (add mul : ℕ → ℕ → ℕ) (lt : ℕ → ℕ → Prop) (n₀ n₁ : ℕ),
    Computable₂ add → Computable₂ mul →
    (∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ a b, lt a b ↔ f a b = true) →
    IsModelPA (⟨n₀, n₁, add, mul, lt⟩ : Str ℕ) →
    Nonempty (Iso (⟨n₀, n₁, add, mul, lt⟩ : Str ℕ) stdNat)

/-! ## Sanity section

The hypotheses can all hold at once: the standard model itself is recursive and a model of PA. -/

theorem stdNat_isModelPA : IsModelPA stdNat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [stdNat]
  · intro x y h; simpa [stdNat] using h
  · intro x; simp [stdNat]
  · intro x y; simp [stdNat]; omega
  · intro x; simp [stdNat]
  · intro x y; simp [stdNat, Nat.mul_succ]
  · intro x y
    simp only [stdNat]
    constructor
    · intro h; exact ⟨y - x - 1, by omega⟩
    · rintro ⟨z, rfl⟩; omega
  · intro φ i v h0 hs a
    induction a with
    | zero => exact h0
    | succ n ih => exact hs n ih

/-- All hypotheses of `Statement` hold together, for the standard model. -/
example :
    Computable₂ (fun a b : ℕ => a + b) ∧ Computable₂ (fun a b : ℕ => a * b) ∧
    (∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ ∀ a b : ℕ, a < b ↔ f a b = true) ∧
    IsModelPA (⟨0, 1, (· + ·), (· * ·), (· < ·)⟩ : Str ℕ) :=
  ⟨Primrec.nat_add.to_comp, Primrec.nat_mul.to_comp,
    ⟨fun a b => decide (a < b), Primrec.nat_lt.decide.to_comp, fun a b => by simp⟩,
    stdNat_isModelPA⟩

/-- The conclusion is attainable: the standard model is isomorphic to itself. -/
example : Nonempty (Iso stdNat stdNat) :=
  ⟨⟨Equiv.refl ℕ, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩⟩

/-! ## Concrete checks -/

/-- The axioms bite: the one-point-like structure on ℕ with everything 0 is not a model (Q1 fails: 0 + 1 = 0). -/
example : ¬ IsModelPA (⟨0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => False⟩ : Str ℕ) := by
  rintro ⟨h1, -⟩
  exact h1 0 rfl

/-- The order axiom Q7 pins `<`: with `≤` in place of `<`, the standard operations are not a model
(for x = y = 3, `3 ≤ 3` but no z has 3 + (z + 1) = 3). -/
example : ¬ IsModelPA (⟨0, 1, (· + ·), (· * ·), (· ≤ ·)⟩ : Str ℕ) := by
  rintro ⟨-, -, -, -, -, -, h7, -⟩
  obtain ⟨z, hz⟩ := (h7 3 3).1 le_rfl
  simp at hz

/-- Truth is computed as expected: in ℕ, `∀ x₀, 0 < x₀ + 1` holds, while `∀ x₀, x₀ < 2` fails at x₀ = 2. -/
example : Sat stdNat (fun _ => 0) (.all 0 (.lt .zero (.add (.var 0) .one))) := by
  intro a; simp [Sat, Term.eval, stdNat]

example : ¬ Sat stdNat (fun _ => 0) (.all 0 (.lt (.var 0) (.add .one .one))) := by
  intro h
  have := h 2
  simp [Sat, Term.eval, stdNat] at this

/-- `Iso` is not vacuous: swapping the roles of 0 and 1 is not an isomorphism of the standard model
(0 must go to 0, but the swap sends 0 to 1). -/
example : ¬ ∃ e : Iso stdNat stdNat, e.toEquiv = Equiv.swap 0 1 := by
  rintro ⟨e, he⟩
  have := e.map_zero
  rw [he] at this
  simp [stdNat] at this

end TuriMath.TennenbaumTheorem.B
