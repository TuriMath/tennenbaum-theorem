import Theorems.TennenbaumTheorem.Repr

/-!
# The Tennenbaum argument inside an abstract model of PA
-/

namespace TuriMath.TennenbaumTheorem.Tenn

open TuriMath.TennenbaumTheorem.B TuriMath.TennenbaumTheorem.Equiv TuriMath.TennenbaumTheorem.Df
  TuriMath.TennenbaumTheorem.Arith TuriMath.TennenbaumTheorem.Num TuriMath.TennenbaumTheorem.Repr

variable {N : Type} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]

/-- positions for a binary function call -/
def pos3 (p0 p1 p2 : ℕ) : Fin 3 → ℕ := ![p0, p1, p2]

/-- `G` (representing a binary function) called with arguments at variables `p0`, `p1`, result at `p2`. -/
def QG (G : (ℕ → N) → Prop) (p0 p1 p2 : ℕ) (v : ℕ → N) : Prop :=
  G (cl 3 (p0 + p1 + p2 + 1) (pos3 p0 p1 p2) v)

lemma dfa_QG {G : (ℕ → N) → Prop} (hG : DfA (stdStr N) G) {p0 p1 p2 : ℕ}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    DfA (stdStr N) (QG G p0 p1 p2) := by
  refine DfA.call hG 3 (p0 + p1 + p2 + 1) (pos3 p0 p1 p2) ?_ ?_
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [pos3]
  · intro k; fin_cases k <;> simp [pos3] <;> omega

/-- the numeral term for `c` -/
def tnum : ℕ → Term
  | 0 => .zero
  | c + 1 => .add (tnum c) .one

lemma eval_tnum (c : ℕ) (v : ℕ → N) : (tnum c).eval (stdStr N) v = (c : N) := by
  induction c with
  | zero => simp [tnum, Term.eval, stdStr]
  | succ c ih => simp [tnum, Term.eval, stdStr] at ih ⊢; rw [ih]

lemma dfa_eq_nat (c i : ℕ) : DfA (stdStr N) (fun v : ℕ → N => v i = (c : N)) :=
  ⟨.eq (.var i) (tnum c), fun v => by simp [Sat, Term.eval, eval_tnum]⟩

lemma dfa_btnum (ia ib ii : ℕ) (c : ℕ) :
    DfA (stdStr N) (fun v : ℕ → N => Bt (v ia) (v ib) (v ii) (c : N)) := by
  let T : Term := .add (.mul (.add (.var ii) .one) (.var ib)) .one
  let q := ia + ib + ii + 1
  refine ⟨notF (.imp (.lt (tnum c) T) (notF (exF q (.eq (.var ia)
    (.add (.mul (.var q) T) (tnum c)))))), fun v => ?_⟩
  have h1 : ia ≠ q := by omega
  have h2 : ib ≠ q := by omega
  have h3 : ii ≠ q := by omega
  simp only [Sat_notF, Sat, Sat_exF, Term.eval, T, eval_tnum, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3, Function.update_self]
  simp only [stdStr, Bt]
  tauto

/-! ### The formulas -/

section Formulas
variable (G : (ℕ → N) → Prop)

/-- "the function value at `(v 3, v 4)` is `c`" -/
def Hit (c : ℕ) (v : ℕ → N) : Prop := QG G 3 4 6 (Function.update v 6 (c : N))

/-- "the function is `0` at `(v 3, u)` for all `u < v 4`" -/
def Pre (v : ℕ → N) : Prop :=
  ∀ u, u < v 4 → QG G 3 5 6 (Function.update (Function.update v 5 u) 6 0)

/-- "`c` is the value at the first non-zero stage `v 4`" -/
def Fst (c : ℕ) (v : ℕ → N) : Prop := Hit G c v ∧ Pre G v

/-- "some stage `t < v 0` is the first non-zero stage, with value `c`" -/
def Theta (c : ℕ) (v : ℕ → N) : Prop := ∃ t, t < v 0 ∧ Fst G c (Function.update v 4 t)

/-- there are `a b` coding the set `{n < v 0 | Theta 1 n}` -/
def Psi (v : ℕ → N) : Prop :=
  ∃ a b, ∀ n, n < v 0 → (Theta G 1 (Function.update (Function.update (Function.update v 1 a) 2 b) 3 n) ↔
    Bt a b n (1 : ℕ))

/-- `Psi` holds at all `m ≤ v 10` (replacing variable `0`). -/
def Phi (v : ℕ → N) : Prop := ∀ m, m ≤ v 10 → Psi G (Function.update v 0 m)

variable {G}

lemma dfa_Hit (hG : DfA (stdStr N) G) (c : ℕ) : DfA (stdStr N) (Hit G c) := by
  refine DfA.congr (DfA.ex 6 ((dfa_eq_nat c 6).and (dfa_QG hG (p0 := 3) (p1 := 4) (p2 := 6)
    (by omega) (by omega) (by omega)))) fun v => ?_
  simp [Hit]

lemma dfa_Pre (hG : DfA (stdStr N) G) : DfA (stdStr N) (Pre G) := by
  refine DfA.congr (DfA.all 5 ((DfA.atom_lt 5 4).imp (DfA.ex 6 ((dfa_eq_nat 0 6).and
    (dfa_QG hG (p0 := 3) (p1 := 5) (p2 := 6) (by omega) (by omega) (by omega)))))) fun v => ?_
  simp [Pre, Function.update_apply]
  exact Iff.rfl

lemma dfa_Fst (hG : DfA (stdStr N) G) (c : ℕ) : DfA (stdStr N) (Fst G c) :=
  (dfa_Hit hG c).and (dfa_Pre hG)

lemma dfa_Theta (hG : DfA (stdStr N) G) (c : ℕ) : DfA (stdStr N) (Theta G c) := by
  refine DfA.congr (DfA.ex 4 ((DfA.atom_lt 4 0).and (dfa_Fst hG c))) fun v => ?_
  simp [Theta]
  exact Iff.rfl

lemma dfa_Psi (hG : DfA (stdStr N) G) : DfA (stdStr N) (Psi G) := by
  refine DfA.congr (DfA.ex 1 (DfA.ex 2 (DfA.all 3 ((DfA.atom_lt 3 0).imp
    ((dfa_Theta hG 1).iff (dfa_btnum 1 2 3 1)))))) fun v => ?_
  simp [Psi]
  exact Iff.rfl

lemma dfa_Phi (hG : DfA (stdStr N) G) : DfA (stdStr N) (Phi G) := by
  refine DfA.congr (DfA.all 0 (((DfA.atom_lt 0 10).or (DfA.atom_eq 0 10)).imp (dfa_Psi hG))) fun v => ?_
  simp [Phi, le_iff_lt_or_eq]
  exact Iff.rfl

end Formulas

section Indep
variable (G : (ℕ → N) → Prop)

lemma QG_idx {p0 p1 p2 : ℕ} (a : N) (u : ℕ → N) (h0 : p0 ≠ 10) (h1 : p1 ≠ 10) (h2 : p2 ≠ 10)
    (hJ : 10 < p0 + p1 + p2 + 1 + 3) :
    QG G p0 p1 p2 (Function.update u 10 a) ↔ QG G p0 p1 p2 u := by
  unfold QG
  have : cl 3 (p0 + p1 + p2 + 1) (pos3 p0 p1 p2) (Function.update u 10 a) =
      cl 3 (p0 + p1 + p2 + 1) (pos3 p0 p1 p2) u := by
    funext k
    by_cases hk : k < 3
    · rw [cl_lt hk, cl_lt hk]
      refine Function.update_of_ne ?_ _ _
      interval_cases k <;> simp [pos3] <;> assumption
    · simp only [cl, hk, dif_neg, not_false_eq_true]
      exact Function.update_of_ne (by omega) _ _
  rw [this]

lemma upd_swap (u : ℕ → N) (i : ℕ) (a b : N) (h : i ≠ 10) :
    Function.update (Function.update u 10 a) i b = Function.update (Function.update u i b) 10 a :=
  Function.update_comm (Ne.symm h) _ _ _

lemma Hit_idx (c : ℕ) (u : ℕ → N) (a : N) : Hit G c (Function.update u 10 a) ↔ Hit G c u := by
  unfold Hit
  rw [upd_swap u 6 a _ (by omega)]
  exact QG_idx G a _ (by omega) (by omega) (by omega) (by omega)

lemma Pre_idx (u : ℕ → N) (a : N) : Pre G (Function.update u 10 a) ↔ Pre G u := by
  unfold Pre
  simp only [Function.update_of_ne (show 4 ≠ 10 by omega)]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [upd_swap u 5 a _ (by omega), upd_swap _ 6 a _ (by omega)]
  exact QG_idx G a _ (by omega) (by omega) (by omega) (by omega)

lemma Fst_idx (c : ℕ) (u : ℕ → N) (a : N) : Fst G c (Function.update u 10 a) ↔ Fst G c u := by
  unfold Fst; rw [Hit_idx, Pre_idx]

lemma Theta_idx (c : ℕ) (u : ℕ → N) (a : N) : Theta G c (Function.update u 10 a) ↔ Theta G c u := by
  unfold Theta
  simp only [Function.update_of_ne (show 0 ≠ 10 by omega)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [upd_swap u 4 a _ (by omega)]
  exact Fst_idx G c _ a

lemma Psi_idx (u : ℕ → N) (a : N) : Psi G (Function.update u 10 a) ↔ Psi G u := by
  unfold Psi
  simp only [Function.update_of_ne (show 0 ≠ 10 by omega)]
  refine exists_congr fun x => exists_congr fun y => forall_congr' fun n => imp_congr_right fun _ => ?_
  rw [upd_swap u 1 a _ (by omega), upd_swap _ 2 a _ (by omega), upd_swap _ 3 a _ (by omega)]
  rw [Theta_idx]

end Indep

variable (hN : PAModel N)
include hN

section
variable {h : ℕ → ℕ → ℕ} {G : (ℕ → N) → Prop}
  (hG : Rep 2 (fun x : List.Vector ℕ 2 => h (x.get 0) (x.get 1)) G)
include hG

lemma QG_F1 {p0 p1 p2 : ℕ} (n t : ℕ) (v : ℕ → N) (h0 : v p0 = (n : N)) (h1 : v p1 = (t : N))
    (h2 : v p2 = ((h n t : ℕ) : N)) : QG G p0 p1 p2 v := by
  refine hG.2.1 ⟨[n, t], rfl⟩ _ (fun i => ?_) ?_
  · fin_cases i
    · rw [cl_lt (by omega)]; exact h0
    · rw [cl_lt (by omega)]; exact h1
  · rw [cl_lt (by omega)]; exact h2

lemma QG_F2 {p0 p1 p2 q0 q1 q2 : ℕ} (v v' : ℕ → N) (a : QG G p0 p1 p2 v) (b : QG G q0 q1 q2 v')
    (h0 : v p0 = v' q0) (h1 : v p1 = v' q1) : v p2 = v' q2 := by
  have := hG.2.2 _ _ (fun i hi => ?_) a b
  · rw [cl_lt (by omega), cl_lt (by omega)] at this
    simpa [pos3] using this
  · interval_cases i
    · rw [cl_lt (by omega), cl_lt (by omega)]; simpa [pos3] using h0
    · rw [cl_lt (by omega), cl_lt (by omega)]; simpa [pos3] using h1
end



section Std
variable {h : ℕ → ℕ → ℕ} {G : (ℕ → N) → Prop}
  (hG : Rep 2 (fun x : List.Vector ℕ 2 => h (x.get 0) (x.get 1)) G)
include hG

/-- the ℕ-level meaning of `Fst` -/
def FH (h : ℕ → ℕ → ℕ) (c n t : ℕ) : Prop := h n t = c ∧ ∀ u < t, h n u = 0

lemma Hit_std (c n t : ℕ) (v : ℕ → N) (h3 : v 3 = (n : N)) (h4 : v 4 = (t : N)) :
    Hit G c v ↔ h n t = c := by
  unfold Hit
  constructor
  · intro A
    have B : QG G 3 4 6 (Function.update v 6 ((h n t : ℕ) : N)) :=
      QG_F1 hN hG n t _ (by simpa using h3) (by simpa using h4) (by simp)
    have := QG_F2 hN hG _ _ A B (by simp [h3]) (by simp [h4])
    simp at this
    exact_mod_cast this.symm
  · intro e
    refine QG_F1 hN hG n t _ (by simpa using h3) (by simpa using h4) (by simp [e])

lemma Pre_std (n t : ℕ) (v : ℕ → N) (h3 : v 3 = (n : N)) (h4 : v 4 = (t : N)) :
    Pre G v ↔ ∀ u < t, h n u = 0 := by
  unfold Pre
  constructor
  · intro A u hu
    have hu' : (u : N) < v 4 := by rw [h4]; exact_mod_cast hu
    have A' := A u hu'
    have B : QG G 3 5 6 (Function.update (Function.update v 5 (u : N)) 6 ((h n u : ℕ) : N)) :=
      QG_F1 hN hG n u _ (by simpa using h3) (by simp) (by simp)
    have := QG_F2 hN hG _ _ A' B (by simp [h3]) (by simp)
    simp at this
    exact_mod_cast this.symm
  · intro A u hu
    rw [h4] at hu
    obtain ⟨j, hj, rfl⟩ := hN.lt_natCast hu
    refine QG_F1 hN hG n j _ (by simpa using h3) (by simp) (by simp [A j hj])

lemma Fst_std (c n t : ℕ) (v : ℕ → N) (h3 : v 3 = (n : N)) (h4 : v 4 = (t : N)) :
    Fst G c v ↔ FH h c n t := by
  unfold Fst FH
  rw [Hit_std hN hG c n t v h3 h4, Pre_std hN hG n t v h3 h4]

lemma Fst_disjoint (c1 c2 : ℕ) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h12 : c1 ≠ c2) (v v' : ℕ → N)
    (h3 : v 3 = v' 3) (A : Fst G c1 v) (B : Fst G c2 v') : False := by
  obtain ⟨A1, A2⟩ := A
  obtain ⟨B1, B2⟩ := B
  rcases lt_trichotomy (v 4) (v' 4) with hlt | heq | hgt
  · have := B2 (v 4) hlt
    have := QG_F2 hN hG _ _ A1 this (by simp [h3]) (by simp)
    simp at this
    exact h1 (by exact_mod_cast this)
  · have := QG_F2 hN hG _ _ A1 B1 (by simp [h3]) (by simp [heq])
    simp at this
    exact h12 (by exact_mod_cast this)
  · have := A2 (v' 4) hgt
    have := QG_F2 hN hG _ _ B1 this (by simp [h3]) (by simp)
    simp at this
    exact h2 (by exact_mod_cast this)


lemma Psi_std (w : ℕ → N) (k : ℕ) : Psi G (Function.update w 0 (k : N)) := by
  classical
  let θ : ℕ → Prop := fun j => ∃ t < k, FH h 1 j t
  obtain ⟨A, B, hAB⟩ := beta_exists (fun j => if θ j then 1 else 0) k
  refine ⟨(A : N), (B : N), fun n hn => ?_⟩
  simp only [Function.update_self] at hn
  obtain ⟨j, hj, rfl⟩ := hN.lt_natCast hn
  have h1 : Theta G 1 (Function.update (Function.update (Function.update (Function.update w 0 (k : N)) 1
      (A : N)) 2 (B : N)) 3 (j : N)) ↔ θ j := by
    unfold Theta
    simp only [Function.update_of_ne (show 0 ≠ 3 by omega), Function.update_of_ne (show 0 ≠ 2 by omega),
      Function.update_of_ne (show 0 ≠ 1 by omega), Function.update_self]
    constructor
    · rintro ⟨t, ht, hF⟩
      obtain ⟨t', ht', rfl⟩ := hN.lt_natCast ht
      refine ⟨t', ht', ?_⟩
      exact (Fst_std hN hG 1 j t' _ (by simp) (by simp)).1 hF
    · rintro ⟨t', ht', hF⟩
      refine ⟨(t' : N), by exact_mod_cast ht', ?_⟩
      exact (Fst_std hN hG 1 j t' _ (by simp) (by simp)).2 hF
  rw [h1]
  rw [hN.Bt_cast A B j 1]
  obtain ⟨hlt, q, hq⟩ := hAB j hj.le
  by_cases hθ : θ j
  · simp only [hθ, if_true] at hlt hq
    exact ⟨fun _ => ⟨hlt, q, hq⟩, fun _ => hθ⟩
  · simp only [hθ, if_false] at hlt hq
    simp only [hθ, false_iff, not_and]
    rintro h1 ⟨q', hq'⟩
    have e1 : A % ((j + 1) * B + 1) = 0 := by rw [hq]; simp
    have e2 : A % ((j + 1) * B + 1) = 1 := by
      rw [hq', Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h1
    omega


/-- **The separation.** In a nonstandard model, some `a b` separate the sets
`{n | ∃ t, FH 1 n t}` and `{n | ∃ t, FH 2 n t}` through the β-relation. -/
theorem separation {e : N} (he : ∀ k : ℕ, e ≠ (k : N)) :
    ∃ a b : N, (∀ n t, FH h 1 n t → Bt a b (n : N) ((1 : ℕ) : N)) ∧
      (∀ n t, FH h 2 n t → ¬ Bt a b (n : N) ((1 : ℕ) : N)) := by
  obtain ⟨c, hc, hP⟩ := hN.overspill (dfa_Psi hG.1) (i := 0) (j := 10) (by omega)
    (fun w a => Psi_idx G w a) (fun w k => Psi_std hN hG w k) he (fun _ => 0)
  obtain ⟨a, b, hab⟩ := hP
  refine ⟨a, b, fun n t hF => ?_, fun n t hF hB => ?_⟩
  · have := (hab (n : N) (by simpa using hc n)).1
    apply this
    refine ⟨(t : N), by simpa using hc t, ?_⟩
    exact (Fst_std hN hG 1 n t _ (by simp) (by simp)).2 hF
  · have := (hab (n : N) (by simpa using hc n)).2 hB
    obtain ⟨t', ht', hF'⟩ := this
    have hF2 : Fst G 2 (Function.update (Function.update (Function.update (Function.update
        (Function.update (fun _ => (0 : N)) 0 c) 1 a) 2 b) 3 (n : N)) 4 (t : N)) :=
      (Fst_std hN hG 2 n t _ (by simp) (by simp)).2 hF
    exact Fst_disjoint hN hG 1 2 (by omega) (by omega) (by omega) _ _ (by simp) hF' hF2

end Std

end TuriMath.TennenbaumTheorem.Tenn
