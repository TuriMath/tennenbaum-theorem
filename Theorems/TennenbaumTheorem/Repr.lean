import Theorems.TennenbaumTheorem.Num

/-!
# Representability of primitive recursive functions in models of PA
-/

namespace TuriMath.TennenbaumTheorem.Repr

open TuriMath.TennenbaumTheorem.B TuriMath.TennenbaumTheorem.Equiv TuriMath.TennenbaumTheorem.Df
  TuriMath.TennenbaumTheorem.Arith TuriMath.TennenbaumTheorem.Num

variable {N : Type} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]

/-- `exs m F R v`: there are values for the variables `F, …, F+m-1` making `R` true. -/
def exs : ℕ → ℕ → ((ℕ → N) → Prop) → ((ℕ → N) → Prop)
  | 0, _, R => R
  | m + 1, F, R => fun v => ∃ a, exs m (F + 1) R (Function.update v F a)

lemma dfa_exs {R : (ℕ → N) → Prop} (hR : DfA (stdStr N) R) :
    ∀ (m F : ℕ), DfA (stdStr N) (exs m F R) := by
  intro m
  induction m with
  | zero => intro F; exact hR
  | succ m ih => intro F; exact DfA.ex F (ih (F + 1))

lemma exs_iff (R : (ℕ → N) → Prop) : ∀ (m F : ℕ) (v : ℕ → N),
    exs m F R v ↔ ∃ w : ℕ → N, (∀ i, i < F ∨ F + m ≤ i → w i = v i) ∧ R w := by
  intro m
  induction m with
  | zero =>
    intro F v
    constructor
    · intro h; exact ⟨v, fun _ _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩
      have : w = v := funext fun i => hw i (by omega)
      rwa [this] at h
  | succ m ih =>
    intro F v
    simp only [exs, ih]
    constructor
    · rintro ⟨a, w, hw, h⟩
      refine ⟨w, fun i hi => ?_, h⟩
      rcases hi with hi | hi
      · rw [hw i (Or.inl (by omega)), Function.update_of_ne (by omega)]
      · rw [hw i (Or.inr (by omega)), Function.update_of_ne (by omega)]
    · rintro ⟨w, hw, h⟩
      refine ⟨w F, w, fun i hi => ?_, h⟩
      rcases hi with hi | hi
      · by_cases hiF : i = F
        · simp [hiF]
        · rw [Function.update_of_ne hiF]; exact hw i (Or.inl (by omega))
      · rw [Function.update_of_ne (by omega)]; exact hw i (Or.inr (by omega))

lemma dfa_forall_fin : ∀ (n : ℕ) (P : Fin n → (ℕ → N) → Prop),
    (∀ i, DfA (stdStr N) (P i)) → DfA (stdStr N) (fun v => ∀ i, P i v) := by
  intro n
  induction n with
  | zero => intro P _; exact DfA.congr (DfA.const True) fun v => by simp
  | succ n ih =>
    intro P hP
    exact DfA.congr ((hP 0).and (ih (fun i => P i.succ) (fun i => hP _))) fun v =>
      (Fin.forall_fin_succ (P := fun i => P i v)).symm

/-- Calling a representing predicate with prescribed argument positions. -/
lemma DfA.call {G : (ℕ → N) → Prop} (hG : DfA (stdStr N) G) (K J : ℕ) (t : Fin K → ℕ)
    (ht : Function.Injective t) (hJ : ∀ k, t k < J) :
    DfA (stdStr N) (fun v => G (fun k => if h : k < K then v (t ⟨k, h⟩) else v (J + k))) := by
  have hinj : Function.Injective (fun k => if h : k < K then t ⟨k, h⟩ else J + k) := by
    intro a b hab
    simp only at hab
    split_ifs at hab with h1 h2 h2
    · have := ht hab; simpa using this
    · have := hJ ⟨a, h1⟩; omega
    · have := hJ ⟨b, h2⟩; omega
    · omega
  refine DfA.congr (hG.rename hinj) fun v => ?_
  have : (v ∘ fun k => if h : k < K then t ⟨k, h⟩ else J + k) =
      fun k => if h : k < K then v (t ⟨k, h⟩) else v (J + k) := by
    funext k; by_cases h : k < K <;> simp [h]
  rw [this]


lemma beta_exists (s : ℕ → ℕ) (k : ℕ) :
    ∃ A B : ℕ, ∀ j ≤ k, s j < (j + 1) * B + 1 ∧ ∃ q, A = q * ((j + 1) * B + 1) + s j := by
  let l : List ℕ := (List.range (k + 1)).map s
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, fun j hj => ?_⟩
  have hl : j < l.length := by simp [l]; omega
  have := Nat.beta_unbeta_coe l ⟨j, hl⟩
  simp [Nat.beta, l] at this
  change (Nat.unbeta l).unpair.1 % ((j + 1) * (Nat.unbeta l).unpair.2 + 1) = s j at this
  have hD : 0 < (j + 1) * (Nat.unbeta l).unpair.2 + 1 := by omega
  refine ⟨by rw [← this]; exact Nat.mod_lt _ hD, (Nat.unbeta l).unpair.1 /
    ((j + 1) * (Nat.unbeta l).unpair.2 + 1), ?_⟩
  rw [← this]
  exact (Nat.div_add_mod' _ _).symm

/-- the assignment used when calling the step function: variable `Fb+3, Fb+4, Fb+5` are overwritten. -/
def upd3 (Fb : ℕ) (w : ℕ → N) (i ui uj : N) : ℕ → N :=
  Function.update (Function.update (Function.update w (Fb + 3) i) (Fb + 4) ui) (Fb + 5) uj

/-- `G` represents `f` (of arity `n`): inputs at variables `0..n-1`, output at variable `n`. -/
def Rep (n : ℕ) (f : List.Vector ℕ n → ℕ) (G : (ℕ → N) → Prop) : Prop :=
  DfA (stdStr N) G ∧
  (∀ (x : List.Vector ℕ n) (v : ℕ → N), (∀ i : Fin n, v i = ((x.get i : ℕ) : N)) →
      v n = ((f x : ℕ) : N) → G v) ∧
  (∀ v w : ℕ → N, (∀ i, i < n → v i = w i) → G v → G w → v n = w n)

/-- argument placement: position `k < K` reads variable `t k`, positions `≥ K` read `J + k`. -/
def cl (K J : ℕ) (t : Fin K → ℕ) (v : ℕ → N) : ℕ → N :=
  fun k => if h : k < K then v (t ⟨k, h⟩) else v (J + k)

lemma cl_lt {K J : ℕ} {t : Fin K → ℕ} {v : ℕ → N} {k : ℕ} (h : k < K) :
    cl K J t v k = v (t ⟨k, h⟩) := by simp [cl, h]

/-- positions for the call to `f` in the recursion step (inputs: tail at `1..n`, output at `n+4`). -/
def tfn (n : ℕ) : Fin (n + 1) → ℕ := fun k => if (k : ℕ) < n then k + 1 else n + 2 + 2

/-- positions for the call to `g` in the recursion step. -/
def tgn (n : ℕ) : Fin (n + 2 + 1) → ℕ := fun k => if (k : ℕ) = 0 then n + 2 + 3 else
  if (k : ℕ) = 1 then n + 2 + 4 else if (k : ℕ) < n + 2 then k - 1 else n + 2 + 5

lemma fcall_eval (n : ℕ) (w : ℕ → N) {k : ℕ} (hk : k < n + 1) :
    cl (n + 1) (n + 2 + 20) (tfn n) w k = if k < n then w (k + 1) else w (n + 2 + 2) := by
  rw [cl_lt hk]; simp only [tfn]; split_ifs <;> rfl

lemma gcall_eval (n : ℕ) (w : ℕ → N) (a b c : N) {k : ℕ} (hk : k < n + 2 + 1) :
    cl (n + 2 + 1) (n + 2 + 20) (tgn n) (upd3 (n + 2) w a b c) k =
      if k = 0 then a else if k = 1 then b else if k < n + 2 then w (k - 1) else c := by
  rw [cl_lt hk]
  simp only [tgn, upd3]
  split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> first | rfl | omega

variable (hN : PAModel N)
include hN

lemma rep_prim : ∀ {n : ℕ} {f : List.Vector ℕ n → ℕ}, Nat.Primrec' f →
    ∃ G, Rep (N := N) n f G := by
  intro n f hf
  induction hf with
  | zero =>
    refine ⟨fun v => v 0 = 0, ?_, ?_, ?_⟩
    · exact DfA.congr (DfA.atom_zero 0) fun v => Iff.rfl
    · intro x v _ h; simpa using h
    · intro v w _ hv hw; rw [hv, hw]
  | succ =>
    refine ⟨fun v => v 1 = v 0 + 1, ?_, ?_, ?_⟩
    · exact DfA.congr (DfA.ex 2 ((DfA.atom_one 2).and (DfA.atom_add 1 0 2))) fun v => by
        simp [stdStr]
    · intro x v h0 h
      have h1 : v 0 = ((x.head : ℕ) : N) := by simpa using h0 0
      rw [h, h1]; simp
    · intro v w h hv hw; rw [hv, hw, h 0 (by omega)]
  | get i =>
    rename_i n
    refine ⟨fun v => v n = v i, ?_, ?_, ?_⟩
    · exact DfA.atom_eq n i
    · intro x v h0 h; rw [h, h0 i]
    · intro v w h hv hw; rw [hv, hw, h i i.2]
  | @comp m n f g hf hg ihf ihg =>
    obtain ⟨Gf, hGf⟩ := ihf
    choose Gg hGg using ihg
    let Fb := m + 1
    let tf : Fin (n + 1) → ℕ := fun k => if (k : ℕ) < n then Fb + k else m
    let tg : Fin n → Fin (m + 1) → ℕ := fun i k => if (k : ℕ) < m then k else Fb + i
    have tf_inj : Function.Injective tf := by
      intro a b hab
      simp only [tf, tfn] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
    have tg_inj : ∀ i, Function.Injective (tg i) := by
      intro i a b hab
      simp only [tg, tgn] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
    have tf_lt : ∀ k, tf k < Fb + n + 1 := by
      intro k; simp only [tf]; split_ifs <;> omega
    have tg_lt : ∀ i k, tg i k < Fb + n + 1 := by
      intro i k; simp only [tg]; split_ifs <;> omega
    let body : (ℕ → N) → Prop := fun v =>
      (∀ i : Fin n, Gg i (cl (m + 1) (Fb + n + 1) (tg i) v)) ∧ Gf (cl (n + 1) (Fb + n + 1) tf v)
    refine ⟨exs n Fb body, dfa_exs ?_ n Fb, ?_, ?_⟩
    · refine (dfa_forall_fin n _ fun i => DfA.call (hGg i).1 _ _ _ (tg_inj i) (tg_lt i)).and ?_
      exact DfA.call hGf.1 _ _ _ tf_inj tf_lt
    · intro x v hx hout
      rw [exs_iff]
      let w : ℕ → N := fun i => if h : Fb ≤ i ∧ i < Fb + n then
        (((g ⟨i - Fb, by omega⟩ x : ℕ)) : N) else v i
      have hw1 : ∀ k, k < Fb → w k = v k := by
        intro k hk; simp only [w]; rw [dif_neg (by omega)]
      have hw2 : ∀ i : Fin n, w (Fb + i) = ((g i x : ℕ) : N) := by
        intro i; simp only [w]; rw [dif_pos (by omega)]; simp
      refine ⟨w, fun i hi => ?_, ?_, ?_⟩
      · simp only [w]; rw [dif_neg (by omega)]
      · intro i
        refine (hGg i).2.1 x _ (fun k => ?_) ?_
        · rw [cl_lt (by omega)]; simp only [tg, k.2, if_true]
          rw [hw1 k (by omega)]; exact hx k
        · rw [cl_lt (by omega)]; simp only [tg]; rw [if_neg (by omega)]; exact hw2 i
      · refine hGf.2.1 (List.Vector.ofFn fun i => g i x) _ (fun k => ?_) ?_
        · rw [cl_lt (by omega)]; simp only [tf, k.2, if_true]
          rw [hw2 k]; simp
        · rw [cl_lt (by omega)]; simp only [tf]; rw [if_neg (by omega), hw1 m (by omega)]; exact hout
    · intro v w hvw hv hw
      rw [exs_iff] at hv hw
      obtain ⟨v', hv'1, hv'2, hv'3⟩ := hv
      obtain ⟨w', hw'1, hw'2, hw'3⟩ := hw
      have hz : ∀ i : Fin n, v' (Fb + i) = w' (Fb + i) := by
        intro i
        have := (hGg i).2.2 _ _ (fun k hk => ?_) (hv'2 i) (hw'2 i)
        · rw [cl_lt (by omega), cl_lt (by omega)] at this
          simpa [tg] using this
        · rw [cl_lt (by omega), cl_lt (by omega)]; simp only [tg, hk, if_true]
          rw [hv'1 k (Or.inl (by omega)), hw'1 k (Or.inl (by omega))]
          exact hvw k (by omega)
      have := hGf.2.2 _ _ (fun k hk => ?_) hv'3 hw'3
      · rw [cl_lt (by omega), cl_lt (by omega)] at this
        simp only [tf] at this
        rw [if_neg (by omega)] at this
        rw [hv'1 m (Or.inl (by omega)), hw'1 m (Or.inl (by omega))] at this
        exact this
      · rw [cl_lt (by omega), cl_lt (by omega)]; simp only [tf, hk, if_true]
        exact hz ⟨k, hk⟩
  | @prec n f g hf hg ihf ihg =>
    obtain ⟨Gf, hGf⟩ := ihf
    obtain ⟨Gg, hGg⟩ := ihg
    let Fb := n + 2
    let J := Fb + 20
    let tf := tfn n
    let tg := tgn n
    have tf_inj : Function.Injective tf := by
      intro a b hab
      simp only [tf, tfn] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
    have tg_inj : Function.Injective tg := by
      intro a b hab
      simp only [tg, tgn] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
    have tf_lt : ∀ k, tf k < J := by
      intro k; simp only [tf, tfn, J, Fb]; split_ifs <;> omega
    have tg_lt : ∀ k, tg k < J := by
      intro k; simp only [tg, tgn, J, Fb]; split_ifs <;> omega
    let body : (ℕ → N) → Prop := fun w =>
      Bt (w Fb) (w (Fb + 1)) 0 (w (Fb + 2)) ∧ Gf (cl (n + 1) J tf w) ∧
      (∀ i, i < w 0 → ∃ ui uj, Bt (w Fb) (w (Fb + 1)) i ui ∧ Bt (w Fb) (w (Fb + 1)) (i + 1) uj ∧
        Gg (cl (n + 2 + 1) J tg (upd3 Fb w i ui uj))) ∧
      Bt (w Fb) (w (Fb + 1)) (w 0) (w (n + 1))
    have hbody : DfA (stdStr N) body := by
      refine DfA.congr ((dfa_bt0 Fb (Fb + 1) (Fb + 2)).and ((DfA.call hGf.1 _ _ _ tf_inj tf_lt).and
        ((DfA.all (Fb + 3) ((DfA.atom_lt (Fb + 3) 0).imp (DfA.ex (Fb + 4) (DfA.ex (Fb + 5)
          ((dfa_bt Fb (Fb + 1) (Fb + 3) (Fb + 4)).and ((dfa_bt1 Fb (Fb + 1) (Fb + 3) (Fb + 5)).and
            (DfA.call hGg.1 _ _ _ tg_inj tg_lt))))))).and (dfa_bt Fb (Fb + 1) 0 (n + 1))))) fun w => ?_
      simp only [body, upd3, stdStr, cl, tf, tg]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
      · refine forall_congr' fun a => imp_congr ?_ (exists_congr fun b => exists_congr fun c =>
          and_congr ?_ (and_congr ?_ Iff.rfl))
        · simp
        · simp [Function.update_apply]
        · simp [Function.update_apply]
      · simp
    refine ⟨exs 3 Fb body, dfa_exs hbody 3 Fb, ?_, ?_⟩
    · intro x v hx hout
      let k := x.head
      let xt := x.tail
      let s : ℕ → ℕ := fun j => Nat.rec (f xt) (fun y IH => g (y ::ᵥ IH ::ᵥ xt)) j
      have hsS : ∀ j, s (j + 1) = g (j ::ᵥ s j ::ᵥ xt) := fun j => rfl
      have hs0 : s 0 = f xt := rfl
      have hout' : v (n + 1) = (Nat.cast (s k) : N) := by convert hout using 2
      obtain ⟨A, B, hAB⟩ := beta_exists s k
      have hv0 : v 0 = (k : N) := by simpa [List.Vector.get_zero] using hx 0
      have hvt : ∀ i : Fin n, v (i + 1) = ((xt.get i : ℕ) : N) := by
        intro i; have := hx i.succ; simpa [List.Vector.get_tail_succ, xt] using this
      let w : ℕ → N := fun i => if i = Fb then (A : N) else if i = Fb + 1 then (B : N) else
        if i = Fb + 2 then (Nat.cast (s 0) : N) else v i
      have hbt : ∀ j, j ≤ k → Bt (A : N) (B : N) (j : N) (Nat.cast (s j) : N) :=
        fun j hj => (hN.Bt_cast A B j (s j)).2 (hAB j hj)
      have e1 : w Fb = A := by simp [w]
      have e2 : w (Fb + 1) = B := by simp [w]
      have e3 : w (Fb + 2) = (Nat.cast (s 0) : N) := by simp [w, Fb]
      have hwv : ∀ i, i < Fb ∨ Fb + 3 ≤ i → w i = v i := by
        intro i hi; simp only [w]; split_ifs <;> first | rfl | omega
      have hw0 : w 0 = (k : N) := by rw [hwv 0 (Or.inl (by omega)), hv0]
      rw [exs_iff]
      refine ⟨w, hwv, ?_, ?_, ?_, ?_⟩
      · rw [e1, e2, e3]; simpa using hbt 0 (Nat.zero_le _)
      · refine hGf.2.1 xt _ (fun i => ?_) ?_
        · rw [fcall_eval n w (by omega), if_pos i.2, hwv _ (Or.inl (by omega))]; exact hvt i
        · rw [fcall_eval n w (by omega), if_neg (lt_irrefl n)]
          have : n + 2 + 2 = Fb + 2 := rfl
          rw [this, e3, hs0]
      · intro i hi
        rw [hw0] at hi
        obtain ⟨j, hj, rfl⟩ := hN.lt_natCast hi
        refine ⟨(Nat.cast (s j) : N), (Nat.cast (s (j + 1)) : N), ?_, ?_, ?_⟩
        · rw [e1, e2]; exact hbt j hj.le
        · rw [e1, e2]
          have := (hN.Bt_cast A B (j + 1) (s (j + 1))).2 (hAB (j + 1) hj)
          push_cast at this; exact this
        · refine hGg.2.1 (j ::ᵥ s j ::ᵥ xt) _ (fun i => ?_) ?_
          · rcases i with ⟨i, hi⟩
            rw [gcall_eval n w _ _ _ (by omega)]
            rcases i with _ | _ | i
            · simp
            · simp
              have : (1 : Fin (n + 2)) = Fin.succ (0 : Fin (n + 1)) := rfl
              rw [this, List.Vector.get_cons_succ, List.Vector.get_cons_zero]
            · have e : (⟨i + 1 + 1, hi⟩ : Fin (n + 2)) = Fin.succ (Fin.succ ⟨i, by omega⟩) := rfl
              rw [e, List.Vector.get_cons_succ, List.Vector.get_cons_succ]
              simp only [Fin.val_succ, Fin.val_mk]
              rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              rw [show i + 1 + 1 - 1 = i + 1 from rfl, hwv _ (Or.inl (by omega))]
              exact hvt ⟨i, by omega⟩
          · rw [gcall_eval n w _ _ _ (by omega)]
            simp only [show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, lt_irrefl, if_false]
            exact congrArg _ (hsS j)
      · rw [e1, e2, hw0, hwv (n + 1) (Or.inl (by omega)), hout']; exact hbt k le_rfl
    · intro v w hvw hv hw
      rw [exs_iff] at hv hw
      obtain ⟨v', hv'1, hv'2, hv'3, hv'4, hv'5⟩ := hv
      obtain ⟨w', hw'1, hw'2, hw'3, hw'4, hw'5⟩ := hw
      have etail : ∀ i, i ≤ n → v' i = w' i := by
        intro i hi
        rw [hv'1 i (Or.inl (by omega)), hw'1 i (Or.inl (by omega))]
        exact hvw i (by omega)
      have hu0 : v' (Fb + 2) = w' (Fb + 2) := by
        have := hGf.2.2 _ _ (fun k hk => ?_) hv'3 hw'3
        · rw [fcall_eval n v' (by omega), fcall_eval n w' (by omega), if_neg (lt_irrefl n),
            if_neg (lt_irrefl n)] at this
          exact this
        · rw [fcall_eval n v' (by omega), fcall_eval n w' (by omega), if_pos hk, if_pos hk]
          exact etail (k + 1) (by omega)
      have hseq := hN.seq_unique (v' Fb) (v' (Fb + 1)) (w' Fb) (w' (Fb + 1)) (v' 0) ?_ ?_ (v' 0) le_rfl
        (v' (n + 1)) (w' (n + 1)) hv'5 (by rw [etail 0 (by omega)]; exact hw'5)
      · rw [hv'1 (n + 1) (Or.inl (by omega)), hw'1 (n + 1) (Or.inl (by omega))] at hseq
        exact hseq
      · intro u u' h1 h2
        rw [hN.bt_unique h1 hv'2, hN.bt_unique h2 hw'2, hu0]
      · intro i hi ih u u' h1 h2
        obtain ⟨ui, uj, b1, b2, gc⟩ := hv'4 i hi
        obtain ⟨ui', uj', b1', b2', gc'⟩ := hw'4 i (by rw [← etail 0 (by omega)]; exact hi)
        have hui : ui = ui' := ih ui ui' b1 b1'
        subst hui
        have := hGg.2.2 _ _ (fun k hk => ?_) gc gc'
        · rw [gcall_eval n v' _ _ _ (by omega), gcall_eval n w' _ _ _ (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)] at this
          rw [hN.bt_unique h1 b2, hN.bt_unique h2 b2', this]
        · rw [gcall_eval n v' _ _ _ (by omega), gcall_eval n w' _ _ _ (by omega)]
          split_ifs
          · rfl
          · rfl
          · exact etail _ (by omega)

end TuriMath.TennenbaumTheorem.Repr
