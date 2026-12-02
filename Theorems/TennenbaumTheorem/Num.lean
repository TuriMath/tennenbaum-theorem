import Theorems.TennenbaumTheorem.Arith

/-!
# Abstract models of PA: a discretely ordered commutative semiring with induction
-/

namespace TuriMath.TennenbaumTheorem.Num

open TuriMath.TennenbaumTheorem.B TuriMath.TennenbaumTheorem.Equiv TuriMath.TennenbaumTheorem.Df
  TuriMath.TennenbaumTheorem.Arith

/-- The statement-B structure `(N, 0, 1, +, ×, <)` of an ordered semiring. -/
def stdStr (N : Type) [CommSemiring N] [LT N] : Str N := ⟨0, 1, (· + ·), (· * ·), (· < ·)⟩

variable (N : Type) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]

/-- `N` is a model of PA: induction for all first-order formulas, discreteness, `0` least, and
differences exist. -/
structure PAModel : Prop where
  ind : InductionScheme (stdStr N)
  disc : ∀ x y : N, x < y → x + 1 ≤ y
  nonneg : ∀ x : N, 0 ≤ x
  exdiff : ∀ x y : N, x ≤ y → ∃ z, x + z = y

variable {N}

/-- Induction for definable predicates. -/
lemma PAModel.ind_df (hN : PAModel N) {R : (ℕ → N) → Prop} (hR : DfA (stdStr N) R) (v : ℕ → N)
    (i : ℕ) (h0 : R (Function.update v i 0))
    (hs : ∀ a, R (Function.update v i a) → R (Function.update v i (a + 1))) :
    ∀ a, R (Function.update v i a) := by
  obtain ⟨φ, hφ⟩ := hR
  intro a
  rw [hφ]
  refine hN.ind φ i v ((hφ _).1 h0) (fun a ha => (hφ _).1 (hs a ((hφ _).2 ha))) a


lemma DfA.congr {S : Str N} {R Q : (ℕ → N) → Prop} (h : DfA S R) (e : ∀ v, R v ↔ Q v) : DfA S Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (e v).symm.trans (hφ v)⟩

section Alg
variable (hN : PAModel N)
include hN

lemma PAModel.exists_add_of_le {x y : N} (h : x ≤ y) : ∃ z, y = x + z :=
  (hN.exdiff x y h).imp fun _ hz => hz.symm

lemma PAModel.lt_iff_succ_le {x y : N} : x < y ↔ x + 1 ≤ y :=
  ⟨hN.disc x y, fun h => lt_of_lt_of_le (lt_add_one x) h⟩

/-- uniqueness of remainders -/
lemma PAModel.rem_unique {q q' D u u' : N} (hu : u < D) (hu' : u' < D)
    (e : q * D + u = q' * D + u') : q = q' ∧ u = u' := by
  have key : ∀ q q' u u' : N, u < D → u' < D → q * D + u = q' * D + u' → q ≤ q' := by
    intro q q' u u' hu hu' e
    by_contra hlt
    push Not at hlt
    have h1 : q' + 1 ≤ q := hN.disc _ _ hlt
    have h2 : (q' + 1) * D ≤ q * D := mul_le_mul_of_nonneg_right h1 (hN.nonneg D)
    have h3 : q' * D + D ≤ q * D := by simpa [add_mul] using h2
    have h4 : q' * D + u' < q' * D + D := by gcongr
    have h5 : q' * D + u' < q * D + u := by
      calc q' * D + u' < q' * D + D := h4
        _ ≤ q * D := h3
        _ ≤ q * D + u := le_add_of_nonneg_right (hN.nonneg u)
    rw [e] at h5
    exact lt_irrefl _ h5
  have hq : q = q' := le_antisymm (key q q' u u' hu hu' e) (key q' q u' u hu' hu e.symm)
  subst hq
  exact ⟨rfl, add_left_cancel e⟩

end Alg

section Div
variable (hN : PAModel N)
include hN

lemma PAModel.div_exists (D : N) (hD : 0 < D) : ∀ a : N, ∃ q r, a = q * D + r ∧ r < D := by
  have hdf : DfA (stdStr N) (fun v : ℕ → N => ∃ q r, v 0 = q * v 1 + r ∧ r < v 1) := by
    refine DfA.congr (DfA.ex 2 (DfA.ex 3 (DfA.ex 4 ((DfA.atom_mul 4 2 1).and
      ((DfA.atom_add 0 4 3).and (DfA.atom_lt 3 1)))))) (fun v => ?_)
    simp [stdStr]
  have := hN.ind_df hdf (fun _ => D) 0 ⟨0, 0, by simp, by simpa using hD⟩ ?_
  · intro a
    obtain ⟨q, r, h1, h2⟩ := this a
    simp at h1 h2
    exact ⟨q, r, h1, h2⟩
  · intro a ⟨q, r, h1, h2⟩
    simp at h1 h2 ⊢
    have h3 : r + 1 ≤ D := hN.disc _ _ h2
    rcases h3.lt_or_eq with h3 | h3
    · exact ⟨q, r + 1, by rw [h1]; ring, h3⟩
    · exact ⟨q + 1, 0, by rw [h1, ← h3]; ring, hD⟩

end Div

/-- The Gödel β relation: `u` is the remainder of `a` modulo `(i+1)*b+1`. -/
def Bt (a b i u : N) : Prop := u < (i + 1) * b + 1 ∧ ∃ q, a = q * ((i + 1) * b + 1) + u

lemma dfa_bt (ia ib ii iu : ℕ) :
    DfA (stdStr N) (fun v : ℕ → N => Bt (v ia) (v ib) (v ii) (v iu)) := by
  let T : Term := .add (.mul (.add (.var ii) .one) (.var ib)) .one
  let q := ia + ib + ii + iu + 1
  refine ⟨notF (.imp (.lt (.var iu) T) (notF (exF q (.eq (.var ia)
    (.add (.mul (.var q) T) (.var iu)))))), fun v => ?_⟩
  have h1 : ia ≠ q := by omega
  have h2 : ib ≠ q := by omega
  have h3 : ii ≠ q := by omega
  have h4 : iu ≠ q := by omega
  simp only [Sat_notF, Sat, Sat_exF, Term.eval, T, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4, Function.update_self, stdStr, Bt]
  tauto


lemma dfa_bt0 (ia ib iu : ℕ) :
    DfA (stdStr N) (fun v : ℕ → N => Bt (v ia) (v ib) 0 (v iu)) := by
  let T : Term := .add (.mul (.add .zero .one) (.var ib)) .one
  let q := ia + ib + iu + 1
  refine ⟨notF (.imp (.lt (.var iu) T) (notF (exF q (.eq (.var ia)
    (.add (.mul (.var q) T) (.var iu)))))), fun v => ?_⟩
  have h1 : ia ≠ q := by omega
  have h2 : ib ≠ q := by omega
  have h4 : iu ≠ q := by omega
  simp only [Sat_notF, Sat, Sat_exF, Term.eval, T, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h4, Function.update_self, stdStr, Bt]
  tauto

lemma dfa_bt1 (ia ib ii iu : ℕ) :
    DfA (stdStr N) (fun v : ℕ → N => Bt (v ia) (v ib) (v ii + 1) (v iu)) := by
  let T : Term := .add (.mul (.add (.add (.var ii) .one) .one) (.var ib)) .one
  let q := ia + ib + ii + iu + 1
  refine ⟨notF (.imp (.lt (.var iu) T) (notF (exF q (.eq (.var ia)
    (.add (.mul (.var q) T) (.var iu)))))), fun v => ?_⟩
  have h1 : ia ≠ q := by omega
  have h2 : ib ≠ q := by omega
  have h3 : ii ≠ q := by omega
  have h4 : iu ≠ q := by omega
  simp only [Sat_notF, Sat, Sat_exF, Term.eval, T, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4, Function.update_self, stdStr, Bt]
  tauto

section Numerals
variable (hN : PAModel N)
include hN

lemma PAModel.lt_natCast {x : N} {k : ℕ} (h : x < (k : N)) : ∃ j : ℕ, j < k ∧ x = (j : N) := by
  induction k with
  | zero => simp at h; exact absurd h (not_lt_of_ge (hN.nonneg x))
  | succ k ih =>
    push_cast at h
    have h1 : x + 1 ≤ (k : N) + 1 := hN.disc _ _ h
    have h2 : x ≤ (k : N) := le_of_add_le_add_right h1
    rcases h2.lt_or_eq with h2 | h2
    · obtain ⟨j, hj, hx⟩ := ih h2
      exact ⟨j, by omega, hx⟩
    · exact ⟨k, by omega, h2⟩

lemma PAModel.Bt_cast (a b i u : ℕ) : Bt (a : N) (b : N) (i : N) (u : N) ↔
    (u < (i + 1) * b + 1 ∧ ∃ q : ℕ, a = q * ((i + 1) * b + 1) + u) := by
  unfold Bt
  constructor
  · rintro ⟨h1, q, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    have hq : q ≤ (a : N) := by
      rw [h2]
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * (((i : N) + 1) * b + 1) := by
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity : (0 : N) ≤ ((i : N) + 1) * b)) (hN.nonneg q)
        _ ≤ _ := le_add_of_nonneg_right (hN.nonneg u)
    have hq' : q < ((a + 1 : ℕ) : N) := by push_cast; exact lt_of_le_of_lt hq (lt_add_one _)
    obtain ⟨j, -, hj⟩ := hN.lt_natCast hq'
    refine ⟨j, ?_⟩
    subst hj
    exact_mod_cast h2
  · rintro ⟨h1, q, h2⟩
    refine ⟨by exact_mod_cast h1, q, by exact_mod_cast h2⟩

lemma PAModel.bt_unique {a b i u u' : N} (h : Bt a b i u) (h' : Bt a b i u') : u = u' := by
  obtain ⟨h1, q, h2⟩ := h
  obtain ⟨h1', q', h2'⟩ := h'
  exact (hN.rem_unique h1 h1' (h2.symm.trans h2')).2

/-- Uniqueness of β-sequences, by induction. -/
lemma PAModel.seq_unique (a b a' b' c : N)
    (base : ∀ u u', Bt a b 0 u → Bt a' b' 0 u' → u = u')
    (step : ∀ i, i < c → (∀ u u', Bt a b i u → Bt a' b' i u' → u = u') →
      ∀ u u', Bt a b (i + 1) u → Bt a' b' (i + 1) u' → u = u') :
    ∀ i, i ≤ c → ∀ u u', Bt a b i u → Bt a' b' i u' → u = u' := by
  let R : (ℕ → N) → Prop := fun v => v 5 ≤ v 0 → ∀ u u', Bt (v 1) (v 2) (v 5) u →
    Bt (v 3) (v 4) (v 5) u' → u = u'
  have hR : DfA (stdStr N) R := by
    refine DfA.congr (((DfA.atom_lt 5 0).or (DfA.atom_eq 5 0)).imp
      (DfA.all 6 (DfA.all 7 ((dfa_bt 1 2 5 6).imp ((dfa_bt 3 4 5 7).imp (DfA.atom_eq 6 7))))))
      (fun v => ?_)
    simp [stdStr, R, le_iff_lt_or_eq]
  let v0 : ℕ → N := fun j => if j = 0 then c else if j = 1 then a else if j = 2 then b
    else if j = 3 then a' else if j = 4 then b' else 0
  have key := hN.ind_df hR v0 5 ?_ ?_
  · intro i hi u u' h1 h2
    have := key i
    simpa [R, v0, Function.update_apply] using this hi u u' h1 h2
  · simp only [R, v0]
    intro _ u u' h1 h2
    simpa [Function.update_apply] using base u u' (by simpa [Function.update_apply] using h1)
      (by simpa [Function.update_apply] using h2)
  · intro i ih hi'
    simp only [R, v0] at ih ⊢
    intro u u' h1 h2
    simp [Function.update_apply] at ih hi' h1 h2 ⊢
    have hic : i < c := lt_of_lt_of_le (lt_add_one i) (by simpa [v0] using hi')
    exact step i hic (ih hic.le) u u' h1 h2

/-- a nonstandard element exceeds every numeral -/
lemma PAModel.nonstd_gt {x : N} (hx : ∀ k : ℕ, x ≠ (k : N)) (k : ℕ) : (k : N) < x := by
  by_contra hle
  push Not at hle
  have h1 : x < ((k + 1 : ℕ) : N) := by push_cast; exact lt_of_le_of_lt hle (lt_add_one _)
  obtain ⟨j, -, hj⟩ := hN.lt_natCast h1
  exact hx j hj

/-- **Overspill.** -/
lemma PAModel.overspill {P : (ℕ → N) → Prop} (hP : DfA (stdStr N) P) {i j : ℕ} (hij : i ≠ j)
    (hind : ∀ w a, P (Function.update w j a) ↔ P w)
    (hstd : ∀ w (k : ℕ), P (Function.update w i (k : N))) {e : N} (he : ∀ k : ℕ, e ≠ (k : N))
    (v : ℕ → N) : ∃ c : N, (∀ k : ℕ, (k : N) < c) ∧ P (Function.update v i c) := by
  let R : (ℕ → N) → Prop := fun w => ∀ y, y ≤ w j → P (Function.update w i y)
  have hR : DfA (stdStr N) R := by
    refine DfA.congr (DfA.all i (((DfA.atom_lt i j).or (DfA.atom_eq i j)).imp hP)) fun w => ?_
    simp only [R, stdStr, Function.update_self, Function.update_of_ne hij.symm]
    refine forall_congr' fun y => ?_
    rw [le_iff_lt_or_eq]
  have hcomm : ∀ (w : ℕ → N) (a b : N), Function.update (Function.update w j a) i b =
      Function.update (Function.update w i b) j a := fun w a b => Function.update_comm hij.symm _ _ _
  have hRP : ∀ w x, R (Function.update w j x) → P (Function.update w i x) := by
    intro w x hRx
    have := hRx x (by simp)
    rwa [hcomm, hind] at this
  by_cases hstep : ∀ x, R (Function.update v j x) → R (Function.update v j (x + 1))
  · have base : R (Function.update v j 0) := by
      intro y hy
      have hy0 : y = 0 := le_antisymm (by simpa using hy) (hN.nonneg y)
      subst hy0
      rw [hcomm, hind]
      simpa using hstd v 0
    have all := hN.ind_df hR v j (by simpa using base) (fun a ha => by simpa using hstep a (by simpa using ha))
    refine ⟨e, hN.nonstd_gt he, ?_⟩
    exact hRP v e (all e)
  · push Not at hstep
    obtain ⟨x, hx, hx'⟩ := hstep
    have hxns : ∀ k : ℕ, x ≠ (k : N) := by
      intro k hk
      apply hx'
      intro y hy
      simp only [Function.update_self, hk] at hy
      have h2 : y < ((k + 1 + 1 : ℕ) : N) := by
        push_cast; exact lt_of_le_of_lt hy (lt_add_one _)
      obtain ⟨y', -, hy'⟩ := hN.lt_natCast h2
      subst hy'
      rw [hcomm, hind]
      exact hstd v y'
    exact ⟨x, hN.nonstd_gt hxns, hRP v x hx⟩
end Numerals
end TuriMath.TennenbaumTheorem.Num
