import Theorems.TennenbaumTheorem.Tenn

/-!
# A primitive recursive function whose "first non-zero stage" sets are recursively inseparable
-/

namespace TuriMath.TennenbaumTheorem.Insep

open Nat.Partrec Nat.Partrec.Code TuriMath.TennenbaumTheorem.Tenn

/-- `hh n t = 0` if the `n`-th program has not halted on `n` within `t` steps, and `v + 1` if it has
halted with output `v`. -/
def hh (n t : ℕ) : ℕ := ((evaln t (Denumerable.ofNat Code n) n).map (· + 1)).getD 0

lemma primrec_hh : Primrec₂ hh := by
  have h1 : Primrec fun p : ℕ × ℕ => evaln p.2 (Denumerable.ofNat Code p.1) p.1 :=
    primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair Primrec.fst)
  have h2 : Primrec fun p : ℕ × ℕ => (evaln p.2 (Denumerable.ofNat Code p.1) p.1).map (· + 1) :=
    Primrec.option_map h1 (Primrec.succ.comp Primrec.snd)
  exact Primrec.option_getD.comp h2 (Primrec.const 0)

/-- No recursive set separates the "first stage" sets with values `1` and `2`. -/
theorem insep (X : ℕ → Prop) (hX : ComputablePred X)
    (h1 : ∀ n t, FH hh 1 n t → X n) (h2 : ∀ n t, FH hh 2 n t → ¬ X n) : False := by
  classical
  obtain ⟨f, hf, hXf⟩ := ComputablePred.computable_iff.1 hX
  have hX' : ∀ n, X n ↔ f n = true := fun n => by rw [hXf]
  let g : ℕ → ℕ := fun n => cond (f n) 1 0
  have hg : Computable g := Computable.cond hf (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := exists_code.1 (Partrec.nat_iff.1 hg)
  let e := Encodable.encode c
  have hofNat : Denumerable.ofNat Code e = c := Denumerable.ofNat_encode c
  have hx : g e ∈ eval c e := by rw [hc]; exact Part.mem_some _
  have hex : ∃ k, g e ∈ evaln k c e := evaln_complete.1 hx
  let k0 := Nat.find hex
  have hk0 : g e ∈ evaln k0 c e := Nat.find_spec hex
  have hFH : ∀ d, g e + 1 = d → FH hh d e k0 := by
    rintro d rfl
    refine ⟨?_, fun u hu => ?_⟩
    · have := Option.mem_def.1 hk0
      simp [hh, hofNat, this]
    · have : evaln u c e = Option.none := by
        by_contra hne
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
        have hy' : y ∈ eval c e := evaln_sound hy
        rw [hc] at hy'
        have : y = g e := Part.mem_some_iff.1 hy'
        subst this
        exact Nat.find_min hex hu hy
      simp [hh, hofNat, this]
  by_cases hfe : f e = true
  · have : g e = 1 := by simp [g, hfe]
    exact h2 e k0 (hFH 2 (by omega)) ((hX' e).2 hfe)
  · have : g e = 0 := by simp [g, hfe]
    exact hfe ((hX' e).1 (h1 e k0 (hFH 1 (by omega))))

end TuriMath.TennenbaumTheorem.Insep
