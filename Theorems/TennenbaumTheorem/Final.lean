import Theorems.TennenbaumTheorem.Insep

/-!
# Tennenbaum's theorem (statement B form)
-/

namespace TuriMath.TennenbaumTheorem.Final

open TuriMath.TennenbaumTheorem.B TuriMath.TennenbaumTheorem.Equiv TuriMath.TennenbaumTheorem.Df
  TuriMath.TennenbaumTheorem.Arith TuriMath.TennenbaumTheorem.Num TuriMath.TennenbaumTheorem.Repr
  TuriMath.TennenbaumTheorem.Tenn TuriMath.TennenbaumTheorem.Insep

/-- the carrier of a structure, with its own (semiring) instances when `S` is a model of PA -/
def Mod {N : Type} (S : Str N) : Type := N

section
variable {N : Type} {S : Str N}

noncomputable instance instCS [hf : Fact (IsModelPA S)] : CommSemiring (Mod S) :=
  commSemiringOf (S := S) hf.out
noncomputable instance instLO [hf : Fact (IsModelPA S)] : LinearOrder (Mod S) :=
  linearOrderOf (S := S) hf.out
instance instSO [hf : Fact (IsModelPA S)] : IsStrictOrderedRing (Mod S) := isStrict (S := S) hf.out

theorem paModel [hf : Fact (IsModelPA S)] : PAModel (Mod S) := by
  obtain ⟨as, ac, ms, mc, dist, a0, m1, tr, irr, tri, mono, mmono, ex, ⟨l01, one_le⟩, zle⟩ :=
    pam_of_model hf.out
  have q7 := hf.out.2.2.2.2.2.2.1
  have hnn : ∀ x : Mod S, 0 ≤ x := fun x => by
    show S.lt S.zero x ∨ S.zero = x
    exact zle x
  refine ⟨hf.out.2.2.2.2.2.2.2, ?_, hnn, ?_⟩
  · intro x y hxy
    have key : ∃ z : Mod S, S.add x (S.add z S.one) = y := (q7 x y).1 hxy
    obtain ⟨z, hz⟩ := key
    have : y = (x + 1) + z := by rw [← hz]; show x + (z + 1) = x + 1 + z; ring
    rw [this]
    exact le_add_of_nonneg_right (hnn z)
  · intro x y hxy
    rcases (show S.lt x y ∨ x = y from hxy) with h | h
    · have key : ∃ z : Mod S, S.add x z = y := ex x y h
      obtain ⟨z, hz⟩ := key
      exact ⟨z, hz⟩
    · exact ⟨0, by rw [h]; exact (a0 y).1⟩

/-- if every element is a numeral, the model is isomorphic to the standard model -/
theorem iso_of_standard {S : Str ℕ} [hf : Fact (IsModelPA S)]
    (hstd : ∀ x : Mod S, ∃ k : ℕ, x = (Nat.cast k : Mod S)) : Nonempty (Iso S stdNat) := by
  let e : ℕ ≃ Mod S := Equiv.ofBijective (Nat.cast : ℕ → Mod S)
    ⟨Nat.cast_injective, fun x => by obtain ⟨k, hk⟩ := hstd x; exact ⟨k, hk.symm⟩⟩
  have he : ∀ k : ℕ, e.symm (Nat.cast k : Mod S) = k := fun k => e.symm_apply_apply k
  refine ⟨⟨e.symm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := he 0; rw [Nat.cast_zero] at this; exact this
  · have := he 1; rw [Nat.cast_one] at this; exact this
  · intro x y
    obtain ⟨k, rfl⟩ := hstd x
    obtain ⟨l, rfl⟩ := hstd y
    have h1 : S.add (Nat.cast k : Mod S) (Nat.cast l : Mod S) = (Nat.cast (k + l) : Mod S) := by push_cast; rfl
    show e.symm (S.add (Nat.cast k : Mod S) (Nat.cast l : Mod S)) = e.symm (Nat.cast k) + e.symm (Nat.cast l)
    rw [h1, he, he, he]
  · intro x y
    obtain ⟨k, rfl⟩ := hstd x
    obtain ⟨l, rfl⟩ := hstd y
    have h1 : S.mul (Nat.cast k : Mod S) (Nat.cast l : Mod S) = (Nat.cast (k * l) : Mod S) := by push_cast; rfl
    show e.symm (S.mul (Nat.cast k : Mod S) (Nat.cast l : Mod S)) = e.symm (Nat.cast k) * e.symm (Nat.cast l)
    rw [h1, he, he, he]
  · intro x y
    obtain ⟨k, rfl⟩ := hstd x
    obtain ⟨l, rfl⟩ := hstd y
    show S.lt (Nat.cast k : Mod S) (Nat.cast l : Mod S) ↔ e.symm (Nat.cast k) < e.symm (Nat.cast l)
    rw [he, he]; exact Nat.cast_lt (α := Mod S)
end


open Nat.Partrec in
lemma exists_search (add mul : ℕ → ℕ → ℕ) (fl : ℕ → ℕ → Bool) (ha : Computable₂ add)
    (hm : Computable₂ mul) (hfl : Computable₂ fl) (D : ℕ → ℕ) (hD : Computable D) (a : ℕ)
    (hex : ∀ n, ∃ q r, add (mul q (D n)) r = a ∧ fl r (D n) = true) :
    ∃ R : ℕ → ℕ, Computable R ∧ ∀ n, ∃ q, add (mul q (D n)) (R n) = a ∧ fl (R n) (D n) = true := by
  classical
  let test : ℕ → ℕ → Bool := fun n m =>
    cond (decide (add (mul m.unpair.1 (D n)) m.unpair.2 = a)) (fl m.unpair.2 (D n)) false
  have hu1 : Computable fun p : ℕ × ℕ => p.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun p : ℕ × ℕ => p.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hDn : Computable fun p : ℕ × ℕ => D p.1 := hD.comp Computable.fst
  have hmul : Computable fun p : ℕ × ℕ => mul p.2.unpair.1 (D p.1) :=
    hm.comp hu1 hDn
  have hadd : Computable fun p : ℕ × ℕ => add (mul p.2.unpair.1 (D p.1)) p.2.unpair.2 :=
    ha.comp hmul hu2
  have heq : Computable fun p : ℕ × ℕ => decide (add (mul p.2.unpair.1 (D p.1)) p.2.unpair.2 = a) :=
    (Primrec.eq.decide.to_comp (α := ℕ)).comp hadd (Computable.const a)
  have hfl' : Computable fun p : ℕ × ℕ => fl p.2.unpair.2 (D p.1) := hfl.comp hu2 hDn
  have htest : Computable₂ test :=
    Computable.cond heq hfl' (Computable.const false)
  have hpart : Partrec₂ fun n m => (test n m : Part Bool) := htest.partrec₂
  have hrf := Partrec.rfind hpart
  have hmap : Partrec fun n => (Nat.rfind (fun m => (test n m : Part Bool))).map (fun m => m.unpair.2) :=
    Partrec.map hrf (Computable.snd.comp (Computable.unpair.comp Computable.snd) |>.to₂ |>.of_eq fun _ => rfl)
  have hex' : ∀ n, ∃ m, test n m = true := by
    intro n
    obtain ⟨q, r, h1, h2⟩ := hex n
    exact ⟨Nat.pair q r, by simp [test, h1, h2]⟩
  have hch : ∀ n, ∃ m ∈ Nat.rfind (fun m => (test n m : Part Bool)), test n m = true := by
    intro n
    obtain ⟨m, hm⟩ := hex' n
    obtain ⟨m', hm', -⟩ := Nat.rfind_min' (p := test n) hm
    exact ⟨m', hm', by simpa using Nat.rfind_spec hm'⟩
  choose M hM1 hM2 using hch
  refine ⟨fun n => (M n).unpair.2, Partrec.of_eq_tot hmap fun n => ?_, fun n => ?_⟩
  · exact Part.mem_map _ (hM1 n)
  · have := hM2 n
    simp only [test] at this
    by_cases h : add (mul (M n).unpair.1 (D n)) (M n).unpair.2 = a
    · simp [h] at this
      exact ⟨(M n).unpair.1, h, this⟩
    · simp [h] at this


/-- numerals of the structure `S` on `ℕ` -/
def numS (S : Str ℕ) : ℕ → ℕ := fun k => Nat.rec S.zero (fun _ x => S.add x S.one) k

lemma computable_numS (n₀ n₁ : ℕ) (add : ℕ → ℕ → ℕ) (ha : Computable₂ add) :
    Computable (numS ⟨n₀, n₁, add, fun _ _ => 0, fun _ _ => True⟩) := by
  have := Computable.nat_rec (f := fun k : ℕ => k) (g := fun _ : ℕ => n₀)
    (h := fun (_ : ℕ) (p : ℕ × ℕ) => add p.2 n₁) Computable.id (Computable.const n₀)
    (ha.comp (Computable.snd.comp Computable.snd) (Computable.const n₁))
  exact this

lemma cast_numS {S : Str ℕ} [Fact (IsModelPA S)] (k : ℕ) : (Nat.cast k : Mod S) = numS S k := by
  induction k with
  | zero => exact Nat.cast_zero
  | succ k ih =>
    rw [Nat.cast_succ, ih]; rfl

theorem primrec'_hh : Nat.Primrec' (fun v : List.Vector ℕ 2 => hh (v.get 0) (v.get 1)) := by
  have := Nat.Primrec'.prim_iff₂.2 primrec_hh
  convert this using 2 with v
  simp [List.Vector.get_zero]
  have : v.tail.head = v.get 1 := by rw [← List.Vector.get_zero, List.Vector.get_tail]; rfl
  rw [this]


/-- view a natural number as an element of `Mod S` -/
def toM {N : Type} (S : Str N) (x : N) : Mod S := x

/-- **Tennenbaum's theorem, statement-B form.** -/
theorem B_main : B.Statement := by
  intro add mul lt n₀ n₁ ha hm hlt hM
  obtain ⟨fl, hfl, hltf⟩ := hlt
  let S : Str ℕ := ⟨n₀, n₁, add, mul, lt⟩
  haveI : Fact (IsModelPA S) := ⟨hM⟩
  by_cases hstd : ∀ x : Mod S, ∃ k : ℕ, x = Nat.cast k
  · exact iso_of_standard hstd
  · exfalso
    push Not at hstd
    obtain ⟨e, he⟩ := hstd
    have hN : PAModel (Mod S) := paModel
    obtain ⟨G, hG⟩ := rep_prim hN primrec'_hh
    obtain ⟨a, b, hA, hB⟩ := separation hN hG he
    let a' : ℕ := a
    let b' : ℕ := b
    let D : ℕ → ℕ := fun n => add (mul (add (numS S n) n₁) b') n₁
    have hnum : Computable (numS S) := computable_numS n₀ n₁ add ha
    have hD : Computable D :=
      ha.comp (hm.comp (ha.comp hnum (Computable.const n₁)) (Computable.const b'))
        (Computable.const n₁)
    have hDn : ∀ n, toM S (D n) = ((Nat.cast n : Mod S) + (1 : Mod S)) * b + (1 : Mod S) := by
      intro n; rw [cast_numS]; rfl
    have hex : ∀ n, ∃ q r, add (mul q (D n)) r = a' ∧ fl r (D n) = true := by
      intro n
      have hpos : (0 : Mod S) < toM S (D n) := by
        rw [hDn]
        exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (hN.nonneg _))
      obtain ⟨q, r, h1, h2⟩ := hN.div_exists (toM S (D n)) hpos a
      exact ⟨q, r, h1.symm, (hltf r (D n)).1 h2⟩
    obtain ⟨R, hR, hRspec⟩ := exists_search add mul fl ha hm hfl D hD a' hex
    have hX : ComputablePred (fun n : ℕ => Bt a b (Nat.cast n : Mod S) (Nat.cast 1 : Mod S)) := by
      refine ComputablePred.computable_iff.2 ⟨fun n => decide (R n = n₁), ?_, ?_⟩
      · exact Primrec.eq.decide.to_comp.comp hR (Computable.const n₁)
      · funext n
        apply propext
        obtain ⟨q, hq1, hq2⟩ := hRspec n
        have hu : toM S (R n) < toM S (D n) := (hltf _ _).2 hq2
        have e1 : a = toM S q * toM S (D n) + toM S (R n) := hq1.symm
        unfold Bt
        rw [← hDn n]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, q', h2⟩
          have := (hN.rem_unique hu h1 (e1.symm.trans h2)).2
          rw [Nat.cast_one] at this
          exact this
        · intro h
          have h' : toM S (R n) = 1 := h
          rw [h'] at hu e1
          rw [Nat.cast_one]
          exact ⟨hu, toM S q, e1⟩
    exact insep _ hX (fun n t h => hA n t h) (fun n t h => hB n t h)

end TuriMath.TennenbaumTheorem.Final
