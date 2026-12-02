import Mathlib

/-!
# Tennenbaum's theorem: statement A (Noether)

Source (issue TuriMath/tennenbaum-theorem#1, quoting Wikipedia, "Tennenbaum's theorem",
after Kaye, *Models of Peano Arithmetic*, 1991):

> A structure `M` in the language of PA is recursive if there are recursive functions `⊕` and
> `⊗` from `ℕ × ℕ` to `ℕ`, a recursive two-place relation `<_M` on `ℕ`, and distinguished
> constants `n₀, n₁` such that `(ℕ, ⊕, ⊗, <_M, n₀, n₁) ≅ M` […]
> Tennenbaum's theorem states that no countable nonstandard model of PA is recursive.

Choices:
* The language of PA is `{0, 1, +, ×, <}` (issue note), built with Mathlib's
  `FirstOrder.Language`. Mathlib's `Language.ring` is not used: it has negation and no `<`.
* PA is Kaye's axiomatisation (Kaye 1991, Ch. 2): the fifteen axioms of `PA⁻` plus the
  induction axiom `∀ ȳ (φ(0,ȳ) ∧ ∀x (φ(x,ȳ) → φ(x+1,ȳ)) → ∀x φ(x,ȳ))` for **every**
  first-order formula `φ(x, ȳ)` with any finite number of parameters `ȳ`.
  Equality is the logical equality of Mathlib's first-order logic.
* A model of PA is any `M : Type` with an `L`-structure satisfying every axiom
  (`M ⊨ PA`, Mathlib's `Theory.Model`).
* "Recursive" for functions `ℕ → ℕ → ℕ` is Mathlib's `Computable₂`; for a two-place relation
  on `ℕ` it is `ComputablePred` of the relation on pairs. The constants `n₀, n₁` are arbitrary
  natural numbers (the source puts no condition on them).
* `≅` is Mathlib's isomorphism of first-order structures, `ℕ ≃[L] M`: a bijection preserving
  `0, 1, +, ×` and `<` (both ways).
* Nonstandard means: not isomorphic (`≃[L]`) to the standard model `(ℕ, 0, 1, +, ×, <)`.
* Models are taken in `Type` (universe 0). A recursive structure is in bijection with `ℕ`,
  so this loses nothing.
-/

namespace TuriMath.TennenbaumTheorem.A

open FirstOrder FirstOrder.Language

/-! ## The language of PA: `{0, 1, +, ×, <}` -/

/-- Function symbols: constants `0`, `1` and binary `+`, `×`. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

/-- Relation symbols: binary `<`. -/
inductive Rel : ℕ → Type
  | lt : Rel 2

/-- The first-order language of PA, `{0, 1, +, ×, <}`. -/
def L : Language := ⟨Func, Rel⟩

/-! ## Terms and formulas -/

section TermsAndFormulas

variable {α : Type} {n : ℕ}

instance : Zero (L.Term α) := ⟨Constants.term (L := L) Func.zero⟩
instance : One (L.Term α) := ⟨Constants.term (L := L) Func.one⟩
instance : Add (L.Term α) := ⟨Functions.apply₂ (L := L) Func.add⟩
instance : Mul (L.Term α) := ⟨Functions.apply₂ (L := L) Func.mul⟩

/-- The atomic formula `t < s`. -/
def lt (t s : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := L) Rel.lt t s

/-- `t ≤ s`, abbreviating `t < s ∨ t = s` (Kaye's definition of `≤`). -/
def le (t s : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  lt t s ⊔ (t =' s)

end TermsAndFormulas

/-! ## Peano arithmetic (Kaye 1991, Ch. 2) -/

/-- The fifteen axioms of `PA⁻` (Kaye 1991, §2.1), as sentences. -/
def PAminus : L.Theory :=
  { -- 1. (x + y) + z = x + (y + z)
    (((&0 + &1) + &2) =' (&0 + (&1 + &2)) : L.BoundedFormula Empty 3).alls,
    -- 2. x + y = y + x
    ((&0 + &1) =' (&1 + &0) : L.BoundedFormula Empty 2).alls,
    -- 3. (x · y) · z = x · (y · z)
    (((&0 * &1) * &2) =' (&0 * (&1 * &2)) : L.BoundedFormula Empty 3).alls,
    -- 4. x · y = y · x
    ((&0 * &1) =' (&1 * &0) : L.BoundedFormula Empty 2).alls,
    -- 5. x · (y + z) = x · y + x · z
    ((&0 * (&1 + &2)) =' (&0 * &1 + &0 * &2) : L.BoundedFormula Empty 3).alls,
    -- 6. x + 0 = x ∧ x · 0 = 0
    (((&0 + 0) =' &0) ⊓ ((&0 * 0) =' 0) : L.BoundedFormula Empty 1).alls,
    -- 7. x · 1 = x
    ((&0 * 1) =' &0 : L.BoundedFormula Empty 1).alls,
    -- 8. x < y ∧ y < z → x < z
    ((lt &0 &1 ⊓ lt &1 &2) ⟹ lt &0 &2 : L.BoundedFormula Empty 3).alls,
    -- 9. ¬ x < x
    (∼(lt &0 &0) : L.BoundedFormula Empty 1).alls,
    -- 10. x < y ∨ x = y ∨ y < x
    (lt &0 &1 ⊔ ((&0 =' &1) ⊔ lt &1 &0) : L.BoundedFormula Empty 2).alls,
    -- 11. x < y → x + z < y + z
    (lt &0 &1 ⟹ lt (&0 + &2) (&1 + &2) : L.BoundedFormula Empty 3).alls,
    -- 12. 0 < z ∧ x < y → x · z < y · z
    ((lt 0 &2 ⊓ lt &0 &1) ⟹ lt (&0 * &2) (&1 * &2) : L.BoundedFormula Empty 3).alls,
    -- 13. x < y → ∃ z, x + z = y
    (lt &0 &1 ⟹ ∃' ((&0 + &2) =' &1) : L.BoundedFormula Empty 2).alls,
    -- 14. 0 < 1 ∧ ∀ x (0 < x → 1 ≤ x)
    (lt 0 1 ⊓ ∀' (lt 0 &0 ⟹ le 1 &0) : L.BoundedFormula Empty 0).alls,
    -- 15. ∀ x (0 ≤ x)
    (le 0 &0 : L.BoundedFormula Empty 1).alls }

/-- The induction axiom for `φ(x, ȳ)`, where `φ` has free variables `Sum.inl i` (the parameters
`y_i`, `i : Fin n`) and `Sum.inr ()` (the induction variable `x`):
`∀ ȳ (φ(0, ȳ) ∧ ∀ x (φ(x, ȳ) → φ(x + 1, ȳ)) → ∀ x φ(x, ȳ))`. -/
noncomputable def inductionAxiom {n : ℕ} (φ : L.Formula (Fin n ⊕ Unit)) : L.Sentence :=
  let x : L.Term (Fin n ⊕ Unit) := Term.var (Sum.inr ())
  let atZero : L.Formula (Fin n) := φ.subst (Sum.elim Term.var fun _ => 0)
  let atSucc : L.Formula (Fin n ⊕ Unit) :=
    φ.subst (Sum.elim (fun i => Term.var (Sum.inl i)) fun _ => x + 1)
  let body : L.Formula (Fin n) :=
    (atZero ⊓ (φ.imp atSucc).iAlls Unit).imp (φ.iAlls Unit)
  (body.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iAlls (Fin n)

/-- First-order Peano arithmetic: `PA⁻` plus induction for every formula with parameters. -/
noncomputable def PA : L.Theory :=
  PAminus ∪ {σ | ∃ (n : ℕ) (φ : L.Formula (Fin n ⊕ Unit)), σ = inductionAxiom φ}

/-! ## Recursive and nonstandard structures -/

/-- The `L`-structure with carrier `M` interpreting `0, 1, +, ×, <` by the given data. -/
@[instance_reducible]
def mkStructure {M : Type} (z o : M) (add mul : M → M → M) (lt : M → M → Prop) :
    L.Structure M where
  funMap := fun {k} f xs =>
    match k, f with
    | _, Func.zero => z
    | _, Func.one => o
    | _, Func.add => add (xs 0) (xs 1)
    | _, Func.mul => mul (xs 0) (xs 1)
  RelMap := fun {k} r xs =>
    match k, r with
    | _, Rel.lt => lt (xs 0) (xs 1)

/-- The standard model `(ℕ, 0, 1, +, ×, <)`. -/
@[instance_reducible]
def stdModel : L.Structure ℕ := mkStructure 0 1 (· + ·) (· * ·) (· < ·)

/-- `M` is **recursive**: there are recursive `⊕, ⊗ : ℕ × ℕ → ℕ`, a recursive two-place
relation `<_M` on `ℕ` and constants `n₀, n₁` with `(ℕ, ⊕, ⊗, <_M, n₀, n₁) ≅ M`. -/
def IsRecursive (M : Type) [L.Structure M] : Prop :=
  ∃ (oplus otimes : ℕ → ℕ → ℕ) (ltM : ℕ → ℕ → Prop) (n₀ n₁ : ℕ),
    Computable₂ oplus ∧ Computable₂ otimes ∧ ComputablePred (fun p : ℕ × ℕ => ltM p.1 p.2) ∧
    Nonempty (@Language.Equiv L ℕ M (mkStructure n₀ n₁ oplus otimes ltM) _)

/-- `M` is **nonstandard**: it is not isomorphic to the standard model. -/
def IsNonstandard (M : Type) [L.Structure M] : Prop :=
  ¬ Nonempty (@Language.Equiv L ℕ M stdModel _)

/-- **Tennenbaum's theorem.** No countable nonstandard model of PA is recursive.

Source → Lean:
* "structure `M` in the language of PA" → `M : Type` with `[L.Structure M]`, `L = {0,1,+,×,<}`
* "model of PA" → `M ⊨ PA` (`PA` = Kaye's `PA⁻` + full first-order induction scheme)
* "countable" → `Countable M` (kept as in the source; a recursive `M` is countable anyway)
* "nonstandard" → `IsNonstandard M` (not `≃[L]` to `(ℕ, 0, 1, +, ×, <)`)
* "recursive functions `⊕, ⊗` from `ℕ × ℕ` to `ℕ`" → `Computable₂ oplus`, `Computable₂ otimes`
* "recursive two-place relation `<_M` on `ℕ`" → `ComputablePred (fun p => ltM p.1 p.2)`
* "distinguished constants `n₀, n₁`" → `n₀ n₁ : ℕ` (interpreting `0` and `1`)
* "`(ℕ, ⊕, ⊗, <_M, n₀, n₁) ≅ M`" → `Nonempty (ℕ ≃[L] M)` for `mkStructure n₀ n₁ ⊕ ⊗ <_M`
* "no … is recursive" → `¬ IsRecursive M` -/
def Statement : Prop :=
  ∀ (M : Type) [L.Structure M], M ⊨ PA → Countable M → IsNonstandard M → ¬ IsRecursive M

/-! ## Sanity section

The hypotheses of `Statement` are: an `L`-structure `M`, `M ⊨ PA`, `Countable M` and
`IsNonstandard M`. We prove they can all hold at once (`sanity_hypotheses_consistent`), with a
countable elementary substructure of the ultrapower `ℕ^ℕ / U` (`U` non-principal) containing the
class of the identity. On the way: the standard model satisfies `PA` (`std_model_PA`). -/

section Sanity

attribute [local instance] stdModel

@[simp] lemma realize_zero {β : Type} (v : β → ℕ) : (0 : L.Term β).realize v = 0 := rfl
@[simp] lemma realize_one {β : Type} (v : β → ℕ) : (1 : L.Term β).realize v = 1 := rfl
@[simp] lemma realize_add {β : Type} (t s : L.Term β) (v : β → ℕ) :
    (t + s).realize v = t.realize v + s.realize v := rfl
@[simp] lemma realize_mul {β : Type} (t s : L.Term β) (v : β → ℕ) :
    (t * s).realize v = t.realize v * s.realize v := rfl
@[simp] lemma realize_lt {β : Type} {n : ℕ} (t s : L.Term (β ⊕ Fin n)) (v : β → ℕ)
    (xs : Fin n → ℕ) :
    (lt t s).Realize v xs ↔ t.realize (Sum.elim v xs) < s.realize (Sum.elim v xs) := Iff.rfl
@[simp] lemma realize_le {β : Type} {n : ℕ} (t s : L.Term (β ⊕ Fin n)) (v : β → ℕ)
    (xs : Fin n → ℕ) :
    (le t s).Realize v xs ↔ t.realize (Sum.elim v xs) ≤ s.realize (Sum.elim v xs) := by
  simp [le, le_iff_lt_or_eq]

/-- The standard model satisfies `PA⁻`. -/
lemma std_model_PAminus : ℕ ⊨ PAminus := by
  refine (Theory.model_iff _).2 fun σ hσ => ?_
  simp only [PAminus, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
  simp [Sentence.Realize] <;> intro xs
  all_goals first
    | omega
    | ring1
    | exact fun h₁ h₂ => by nlinarith
    | exact fun h => ⟨xs 1 - xs 0, show xs 0 + (xs 1 - xs 0) = xs 1 by omega⟩

/-- The standard model satisfies every induction axiom. -/
lemma std_model_induction {n : ℕ} (φ : L.Formula (Fin n ⊕ Unit)) : ℕ ⊨ inductionAxiom φ := by
  simp only [inductionAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_imp, Formula.realize_inf]
  simp only [Formula.Realize, BoundedFormula.realize_subst]
  rintro ys ⟨h0, hs⟩ x
  have key : ∀ k : ℕ, BoundedFormula.Realize φ (Sum.elim ys fun _ => k) default := by
    intro k
    induction k with
    | zero =>
      convert h0 using 2
      rename_i a; rcases a with a | ⟨⟩ <;> rfl
    | succ k ih =>
      have := hs (fun _ => k) (by convert ih using 2; rfl)
      convert this using 2
      rename_i a; rcases a with a | ⟨⟩ <;> rfl
  convert key (x ()) using 2
  rfl


/-- The standard model satisfies `PA`. -/
lemma std_model_PA : ℕ ⊨ PA := by
  refine (Theory.model_iff _).2 fun σ hσ => ?_
  rcases hσ with hσ | ⟨n, φ, rfl⟩
  · exact (Theory.model_iff _).1 std_model_PAminus σ hσ
  · exact std_model_induction φ

/-- Numerals `0, 0 + 1, (0 + 1) + 1, …` as closed terms. -/
def numeral : ℕ → L.Term Empty
  | 0 => 0
  | k + 1 => numeral k + 1

lemma realize_numeral (k : ℕ) (v : Empty → ℕ) : (numeral k).realize v = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

instance (n : ℕ) : Countable (Func n) := by
  refine Function.Injective.countable (f := fun f : Func n =>
    (match n, f with | _, .zero => 0 | _, .one => 1 | _, .add => 2 | _, .mul => 3 : ℕ)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

instance (n : ℕ) : Subsingleton (Rel n) := ⟨fun a b => by cases a; cases b; rfl⟩

lemma L_card_le : L.card ≤ Cardinal.aleph0 := by
  have : Countable L.Symbols := by
    change Countable ((Σ l, Func l) ⊕ (Σ l, Rel l)); infer_instance
  exact Cardinal.mk_le_aleph0

/-- The ultrapower `ℕ^ℕ / U` of the standard model along a non-principal ultrafilter `U`. -/
abbrev Ultra : Type :=
  ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ => ℕ)

lemma ultra_coe_eq (f g : ℕ → ℕ) :
    (f : Ultra) = (g : Ultra) ↔ ∀ᶠ a in (Filter.hyperfilter ℕ : Filter ℕ), f a = g a :=
  Quotient.eq

/-- Łoś: the ultrapower satisfies `PA`. -/
lemma ultra_PA : Ultra ⊨ PA := by
  refine (Theory.model_iff _).2 fun σ hσ => ?_
  rw [Ultraproduct.sentence_realize]
  exact Filter.Eventually.of_forall fun _ => (Theory.model_iff _).1 std_model_PA σ hσ

lemma ultra_numeral (k : ℕ) :
    (numeral k).realize (default : Empty → Ultra) = ((fun _ => k : ℕ → ℕ) : Ultra) := by
  have := Ultraproduct.term_realize_cast (u := Filter.hyperfilter ℕ) (M := fun _ : ℕ => ℕ)
    (fun e : Empty => e.elim) (numeral k)
  have hd : (default : Empty → Ultra) = fun e => ((e.elim : ℕ → ℕ) : Ultra) :=
    funext fun e => e.elim
  refine (congrArg (fun v => (numeral k).realize v) hd).trans (this.trans ?_)
  congr 1
  funext a
  exact realize_numeral k _

/-- **Sanity: the hypotheses of `Statement` can all hold at once.** There is a countable
nonstandard model of `PA`: a countable elementary substructure of the ultrapower containing
the class of the identity map (downward Löwenheim–Skolem). -/
theorem sanity_hypotheses_consistent :
    ∃ (M : Type) (_ : L.Structure M), M ⊨ PA ∧ Countable M ∧ IsNonstandard M := by
  set c : Ultra := ((id : ℕ → ℕ) : Ultra)
  have hinj : Function.Injective (fun k : ℕ => ((fun _ => k : ℕ → ℕ) : Ultra)) := by
    intro a b h
    exact ((ultra_coe_eq _ _).1 h).exists.choose_spec
  have : Infinite Ultra := Infinite.of_injective _ hinj
  obtain ⟨S, hcS, hS⟩ := exists_elementarySubstructure_card_eq L ({c} : Set Ultra)
    Cardinal.aleph0.{0} le_rfl (by simp) (by simpa using L_card_le)
    (by simp)
  refine ⟨S, inferInstance, (ElementarySubstructure.theory_model_iff S PA).2 ultra_PA, ?_, ?_⟩
  · rw [← Cardinal.mk_le_aleph0_iff]
    simp at hS
    exact hS.le
  · rintro ⟨e⟩
    let g : ℕ ↪[L] Ultra := S.subtype.toEmbedding.comp e.toEmbedding
    have key : ∀ k : ℕ, g k = ((fun _ => k : ℕ → ℕ) : Ultra) := by
      intro k
      have h := (HomClass.realize_term g (t := numeral k) (v := default)).symm
      rw [realize_numeral k, show g ∘ (default : Empty → ℕ) = default from funext fun e => e.elim,
        ultra_numeral] at h
      exact h
    obtain ⟨k, hk⟩ := e.surjective ⟨c, hcS rfl⟩
    have h1 : c = ((fun _ => k : ℕ → ℕ) : Ultra) := by
      rw [← key k]; simp [g, hk]
    have h2 := (ultra_coe_eq _ _).1 h1
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton k) h2

/-- Sanity: `IsRecursive` is not vacuous; the standard model is recursive. -/
example : IsRecursive ℕ :=
  ⟨(· + ·), (· * ·), (· < ·), 0, 1, Primrec.nat_add.to_comp, Primrec.nat_mul.to_comp,
    PrimrecPred.computablePred Primrec.nat_lt, ⟨Language.Equiv.refl L ℕ⟩⟩

/-- Sanity: `IsNonstandard` is not trivially true; the standard model is not nonstandard. -/
example : ¬ IsNonstandard ℕ := fun h => h ⟨Language.Equiv.refl L ℕ⟩

end Sanity

end TuriMath.TennenbaumTheorem.A
