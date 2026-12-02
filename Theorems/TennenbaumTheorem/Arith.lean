import Theorems.TennenbaumTheorem.Df

/-!
# A model of PA (statement-B form) is a discretely ordered commutative semiring
-/

namespace TuriMath.TennenbaumTheorem.Arith

open TuriMath.TennenbaumTheorem.B TuriMath.TennenbaumTheorem.Equiv

variable {N : Type} {S : Str N} (h : IsModelPA S)

/-- The commutative semiring structure of a model of PA. -/
def commSemiringOf : CommSemiring N :=
  letI : Add N := ⟨S.add⟩
  letI : Zero N := ⟨S.zero⟩
  letI : One N := ⟨S.one⟩
  letI : Mul N := ⟨S.mul⟩
  { add_assoc := add_assoc' h
    zero_add := zero_add' h
    add_zero := h.2.2.1
    add_comm := add_comm' h
    nsmul := nsmulRec
    mul_assoc := mul_assoc' h
    one_mul := fun a => by show S.mul S.one a = a; rw [mul_comm' h]; exact mul_one' h a
    mul_one := mul_one' h
    zero_mul := zero_mul' h
    mul_zero := h.2.2.2.2.1
    left_distrib := mul_add' h
    right_distrib := add_mul' h
    mul_comm := mul_comm' h }

/-- The linear order of a model of PA. -/
noncomputable def linearOrderOf : LinearOrder N where
  le x y := S.lt x y ∨ x = y
  lt := S.lt
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    obtain ⟨_, _, _, _, _, _, _, tr, _⟩ := pam_of_model h
    rcases hxy with hxy | rfl
    · rcases hyz with hyz | rfl
      · exact Or.inl (tr _ _ _ hxy hyz)
      · exact Or.inl hxy
    · exact hyz
  lt_iff_le_not_ge x y := by
    obtain ⟨_, _, _, _, _, _, _, tr, irr, tri, _⟩ := pam_of_model h
    constructor
    · intro hxy
      refine ⟨Or.inl hxy, ?_⟩
      rintro (hyx | rfl)
      · exact irr _ (tr _ _ _ hxy hyx)
      · exact irr _ hxy
    · rintro ⟨hxy | rfl, hn⟩
      · exact hxy
      · exact (hn (Or.inr rfl)).elim
  le_antisymm x y hxy hyx := by
    obtain ⟨_, _, _, _, _, _, _, tr, irr, tri, _⟩ := pam_of_model h
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | rfl
      · exact (irr _ (tr _ _ _ hxy hyx)).elim
      · rfl
    · rfl
  le_total x y := by
    obtain ⟨_, _, _, _, _, _, _, tr, irr, tri, _⟩ := pam_of_model h
    rcases tri x y with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  toDecidableLE := Classical.decRel _


theorem isStrict : @IsStrictOrderedRing N (commSemiringOf h).toSemiring (linearOrderOf h).toPartialOrder := by
  letI := commSemiringOf h
  letI := linearOrderOf h
  obtain ⟨as, ac, ms, mc, dist, a0, m1, tr, irr, tri, mono, mmono, ex, ⟨l01, one_le⟩, zle⟩ :=
    pam_of_model h
  have hle : ∀ x y : N, x ≤ y ↔ S.lt x y ∨ x = y := fun _ _ => Iff.rfl
  have hlt : ∀ x y : N, x < y ↔ S.lt x y := fun _ _ => Iff.rfl
  have hadd : ∀ x y : N, x + y = S.add x y := fun _ _ => rfl
  have hmul : ∀ x y : N, x * y = S.mul x y := fun _ _ => rfl
  have hzero : (0 : N) = S.zero := rfl
  have hone : (1 : N) = S.one := rfl
  have ale : ∀ a b c : N, a ≤ b → a + c ≤ b + c := by
    intro a b c hab
    rw [hle] at hab ⊢
    rcases hab with hab | rfl
    · exact Or.inl (mono _ _ _ hab)
    · exact Or.inr rfl
  have cancel : ∀ a b c : N, a + b ≤ a + c → b ≤ c := by
    intro a b c hbc
    rcases tri b c with h1 | h1 | h1
    · exact (hle _ _).2 (Or.inl h1)
    · exact (hle _ _).2 (Or.inr h1)
    · have := mono c b a h1
      rw [ac c a, ac b a] at this
      change S.lt (S.add a b) (S.add a c) ∨ S.add a b = S.add a c at hbc
      rcases hbc with hbc | hbc
      · exact (irr _ (tr _ _ _ this hbc)).elim
      · rw [hbc] at this; exact (irr _ this).elim
  exact
    { add_le_add_left := fun a b hab c => ale a b c hab
      le_of_add_le_add_left := fun a b c => cancel a b c
      zero_le_one := (hle _ _).2 (by rcases zle S.one with h1 | h1; exacts [Or.inl h1, Or.inr h1])
      exists_pair_ne := ⟨0, 1, fun e => irr _ (by rw [hzero, hone] at e; rw [e] at l01; exact l01)⟩
      mul_lt_mul_of_pos_left := by
        intro a ha b c hbc
        have := mmono b c a ha hbc
        show S.lt (S.mul a b) (S.mul a c)
        rw [mc a b, mc a c]; exact this
      mul_lt_mul_of_pos_right := by
        intro a ha b c hbc
        exact mmono b c a ha hbc }

end TuriMath.TennenbaumTheorem.Arith
