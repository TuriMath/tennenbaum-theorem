import Theorems.TennenbaumTheorem.A
import Theorems.TennenbaumTheorem.B

open FirstOrder Language TuriMath.TennenbaumTheorem

namespace TuriMath.TennenbaumTheorem.Equiv

open B

def ofL (N : Type) [A.L.Structure N] : B.Str N :=
  ⟨Structure.funMap (L := A.L) A.Func.zero default, Structure.funMap (L := A.L) A.Func.one default,
   fun x y => Structure.funMap (L := A.L) A.Func.add ![x, y],
   fun x y => Structure.funMap (L := A.L) A.Func.mul ![x, y],
   fun x y => Structure.RelMap (L := A.L) A.Rel.lt ![x, y]⟩

section AFacts
variable {N : Type} [A.L.Structure N] {β : Type}

@[simp] lemma rz (v : β → N) : (0 : A.L.Term β).realize v = (ofL N).zero := by
  have := @Term.realize_constants A.L N _ β (A.Func.zero : A.L.Constants) v
  exact this
@[simp] lemma ro (v : β → N) : (1 : A.L.Term β).realize v = (ofL N).one := by
  have := @Term.realize_constants A.L N _ β (A.Func.one : A.L.Constants) v
  exact this
@[simp] lemma radd (t s : A.L.Term β) (v : β → N) :
    (t + s).realize v = (ofL N).add (t.realize v) (s.realize v) := by
  have := @Term.realize_functions_apply₂ A.L N _ β (A.Func.add : A.L.Functions 2) t s v
  exact this
@[simp] lemma rmul (t s : A.L.Term β) (v : β → N) :
    (t * s).realize v = (ofL N).mul (t.realize v) (s.realize v) := by
  have := @Term.realize_functions_apply₂ A.L N _ β (A.Func.mul : A.L.Functions 2) t s v
  exact this
@[simp] lemma rlt {n : ℕ} (t s : A.L.Term (β ⊕ Fin n)) (v : β → N) (xs : Fin n → N) :
    (A.lt t s).Realize v xs ↔ (ofL N).lt (t.realize (Sum.elim v xs)) (s.realize (Sum.elim v xs)) := by
  have := BoundedFormula.realize_rel₂ (L := A.L) (R := (A.Rel.lt : A.L.Relations 2)) (t₁ := t) (t₂ := s) (v := v) (xs := xs)
  exact this
@[simp] lemma rle {n : ℕ} (t s : A.L.Term (β ⊕ Fin n)) (v : β → N) (xs : Fin n → N) :
    (A.le t s).Realize v xs ↔ (ofL N).lt (t.realize (Sum.elim v xs)) (s.realize (Sum.elim v xs)) ∨ t.realize (Sum.elim v xs) = s.realize (Sum.elim v xs) := by
  simp [A.le]

@[simp] lemma sn0 (xs : Fin 2 → N) (a : N) : (Fin.snoc xs a : Fin 3 → N) 0 = xs 0 := by simp [Fin.snoc]
@[simp] lemma sn1 (xs : Fin 2 → N) (a : N) : (Fin.snoc xs a : Fin 3 → N) 1 = xs 1 := by simp [Fin.snoc]
@[simp] lemma sn2 (xs : Fin 2 → N) (a : N) : (Fin.snoc xs a : Fin 3 → N) 2 = a := by simp [Fin.snoc]
@[simp] lemma sn0' (a : N) : (Fin.snoc (finZeroElim : Fin 0 → N) a : Fin 1 → N) 0 = a := by simp [Fin.snoc]

def PAm (S : B.Str N) : Prop :=
  (∀ x y z, S.add (S.add x y) z = S.add x (S.add y z)) ∧
  (∀ x y, S.add x y = S.add y x) ∧
  (∀ x y z, S.mul (S.mul x y) z = S.mul x (S.mul y z)) ∧
  (∀ x y, S.mul x y = S.mul y x) ∧
  (∀ x y z, S.mul x (S.add y z) = S.add (S.mul x y) (S.mul x z)) ∧
  (∀ x, S.add x S.zero = x ∧ S.mul x S.zero = S.zero) ∧
  (∀ x, S.mul x S.one = x) ∧
  (∀ x y z, S.lt x y → S.lt y z → S.lt x z) ∧
  (∀ x, ¬ S.lt x x) ∧
  (∀ x y, S.lt x y ∨ x = y ∨ S.lt y x) ∧
  (∀ x y z, S.lt x y → S.lt (S.add x z) (S.add y z)) ∧
  (∀ x y z, S.lt S.zero z → S.lt x y → S.lt (S.mul x z) (S.mul y z)) ∧
  (∀ x y, S.lt x y → ∃ z, S.add x z = y) ∧
  (S.lt S.zero S.one ∧ ∀ a, S.lt S.zero a → S.lt S.one a ∨ S.one = a) ∧
  (∀ x, S.lt S.zero x ∨ S.zero = x)

lemma pam : N ⊨ A.PAminus ↔ PAm (ofL N) := by
  rw [Theory.model_iff]
  simp [A.PAminus, Sentence.Realize, PAm]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨fun x y z => by simpa using h1 ![x, y, z], fun x y => by simpa using h2 ![x, y],
      fun x y z => by simpa using h3 ![x, y, z], fun x y => by simpa using h4 ![x, y],
      fun x y z => by simpa using h5 ![x, y, z], fun x => by simpa using h6 ![x],
      fun x => by simpa using h7 ![x], fun x y z => by simpa using h8 ![x, y, z],
      fun x => by simpa using h9 ![x], fun x y => by simpa using h10 ![x, y],
      fun x y z => by simpa using h11 ![x, y, z], fun x y z => by simpa using h12 ![x, y, z],
      fun x y => by simpa using h13 ![x, y], h14, fun x => by simpa using h15 ![x]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨fun xs => h1 _ _ _, fun xs => h2 _ _, fun xs => h3 _ _ _, fun xs => h4 _ _,
      fun xs => h5 _ _ _, fun xs => h6 _, fun xs => h7 _, fun xs => h8 _ _ _,
      fun xs => h9 _, fun xs => h10 _ _, fun xs => h11 _ _ _, fun xs => h12 _ _ _,
      fun xs => h13 _ _, h14, fun xs => h15 _⟩

end AFacts

section Algebra

variable {N : Type}

/-- Assignment: variable 0 ↦ a, variable 1 ↦ y, all others ↦ z. -/
def asg (a y z : N) : ℕ → N := fun j => if j = 0 then a else if j = 1 then y else z

def notF (φ : Formula) : Formula := .imp φ .falsum
def orF (φ ψ : Formula) : Formula := .imp (notF φ) ψ
def exF (j : ℕ) (φ : Formula) : Formula := notF (.all j (notF φ))

@[simp] lemma Sat_notF (S : Str N) (v : ℕ → N) (φ : Formula) : Sat S v (notF φ) ↔ ¬ Sat S v φ :=
  Iff.rfl
lemma Sat_orF (S : Str N) (v : ℕ → N) (φ ψ : Formula) :
    Sat S v (orF φ ψ) ↔ Sat S v φ ∨ Sat S v ψ := by
  simp only [orF, Sat_notF, Sat]; tauto
lemma Sat_exF (S : Str N) (v : ℕ → N) (j : ℕ) (φ : Formula) :
    Sat S v (exF j φ) ↔ ∃ a, Sat S (Function.update v j a) φ := by
  simp only [exF, Sat_notF, Sat]; push Not; rfl

lemma update_asg (a b y z : N) : Function.update (asg a y z) 0 b = asg b y z := by
  funext j; by_cases h : j = 0 <;> simp [asg, Function.update, h]

lemma ind_gen {S : Str N} (hI : InductionScheme S) (φ : Formula) (y z : N) (P : N → Prop)
    (hP : ∀ a, Sat S (asg a y z) φ ↔ P a) (h0 : P S.zero)
    (hs : ∀ a, P a → P (S.add a S.one)) : ∀ a, P a := by
  intro a
  have := hI φ 0 (asg S.zero y z)
  simp only [update_asg] at this
  exact (hP a).1 (this ((hP _).2 h0) (fun a ha => (hP _).2 (hs a ((hP _).1 ha))) a)


section Facts
variable {S : Str N} (h : IsModelPA S)
include h

/-- induction on equations `t = s` in variable 0 with parameters `y`, `z`. -/
lemma ind_eq (t s : Term) (y z : N)
    (h0 : t.eval S (asg S.zero y z) = s.eval S (asg S.zero y z))
    (hs : ∀ a, t.eval S (asg a y z) = s.eval S (asg a y z) →
      t.eval S (asg (S.add a S.one) y z) = s.eval S (asg (S.add a S.one) y z)) :
    ∀ a, t.eval S (asg a y z) = s.eval S (asg a y z) :=
  ind_gen h.2.2.2.2.2.2.2 (.eq t s) y z _ (fun _ => Iff.rfl) h0 hs

lemma zero_add' : ∀ a, S.add S.zero a = a := by
  have := ind_eq h (.add .zero (.var 0)) (.var 0) S.zero S.zero
  simp [Term.eval, asg] at this
  refine this ?_ ?_
  · exact h.2.2.1 _
  · intro a ha; rw [h.2.2.2.1, ha]

lemma succ_add' : ∀ a b, S.add (S.add a S.one) b = S.add (S.add a b) S.one := by
  intro a b
  have := ind_eq h (.add (.add (.var 1) .one) (.var 0)) (.add (.add (.var 1) (.var 0)) .one) a a ?_ ?_ b
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.1]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [h.2.2.2.1, hc, h.2.2.2.1]

lemma add_comm' : ∀ a b, S.add a b = S.add b a := by
  intro a b
  have := ind_eq h (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)) b b ?_ ?_ a
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.1, zero_add' h]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [succ_add' h, hc, h.2.2.2.1]

lemma add_assoc' : ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c) := by
  intro a b c
  have := ind_eq h (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))) a b ?_ ?_ c
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.1]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [h.2.2.2.1, hc, h.2.2.2.1, h.2.2.2.1]

lemma zero_mul' : ∀ a, S.mul S.zero a = S.zero := by
  have := ind_eq h (.mul .zero (.var 0)) .zero S.zero S.zero
  simp [Term.eval, asg] at this
  refine this ?_ ?_
  · exact h.2.2.2.2.1 _
  · intro a ha; rw [h.2.2.2.2.2.1, ha, h.2.2.1]

lemma succ_mul' : ∀ a b, S.mul (S.add a S.one) b = S.add (S.mul a b) b := by
  intro a b
  have : Std.Associative S.add := ⟨add_assoc' h⟩
  have : Std.Commutative S.add := ⟨add_comm' h⟩
  have := ind_eq h (.mul (.add (.var 1) .one) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)) a a ?_ ?_ b
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.1, h.2.2.2.2.1]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [h.2.2.2.2.2.1, hc, h.2.2.2.2.2.1, h.2.2.2.1]
    ac_rfl

lemma mul_comm' : ∀ a b, S.mul a b = S.mul b a := by
  intro a b
  have := ind_eq h (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)) a a ?_ ?_ b
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.2.2.1, zero_mul' h]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [h.2.2.2.2.2.1, hc, succ_mul']
    exact h

lemma mul_add' : ∀ a b c, S.mul a (S.add b c) = S.add (S.mul a b) (S.mul a c) := by
  intro a b c
  have : Std.Associative S.add := ⟨add_assoc' h⟩
  have : Std.Commutative S.add := ⟨add_comm' h⟩
  have := ind_eq h (.mul (.var 1) (.add (.var 2) (.var 0))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))) a b ?_ ?_ c
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.1, h.2.2.2.2.1]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [h.2.2.2.1 b c, h.2.2.2.2.2.1, hc, h.2.2.2.2.2.1]
    ac_rfl

lemma add_mul' : ∀ a b c, S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  intro a b c
  rw [mul_comm' h, mul_add' h, mul_comm' h c, mul_comm' h c]

lemma mul_assoc' : ∀ a b c, S.mul (S.mul a b) c = S.mul a (S.mul b c) := by
  intro a b c
  have := ind_eq h (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))) a b ?_ ?_ c
  · simpa [Term.eval, asg] using this
  · simp [Term.eval, asg, h.2.2.2.2.1]
  · intro c hc
    simp only [Term.eval, asg] at hc ⊢
    simp at hc ⊢
    rw [h.2.2.2.2.2.1, hc, h.2.2.2.2.2.1, mul_add' h]

lemma mul_one' : ∀ a, S.mul a S.one = a := by
  intro a
  have := h.2.2.2.2.2.1 a S.zero
  rw [zero_add' h, h.2.2.2.2.1, zero_add' h] at this
  exact this

lemma add_cancel' : ∀ a b c, S.add a b = S.add a c → b = c := by
  intro a b c
  refine ind_gen h.2.2.2.2.2.2.2 (.imp (.eq (.add (.var 0) (.var 1)) (.add (.var 0) (.var 2)))
    (.eq (.var 1) (.var 2))) b c (fun a => S.add a b = S.add a c → b = c) ?_ ?_ ?_ a
  · intro a; simp [Sat, Term.eval, asg]
  · intro e; simpa [zero_add' h] using e
  · intro a ih e
    rw [succ_add' h, succ_add' h] at e
    exact ih (h.2.1 _ _ e)

lemma pred' : ∀ a, a = S.zero ∨ ∃ z, a = S.add z S.one := by
  intro a
  refine ind_gen h.2.2.2.2.2.2.2 (orF (.eq (.var 0) .zero) (exF 3 (.eq (.var 0) (.add (.var 3) .one))))
    S.zero S.zero (fun a => a = S.zero ∨ ∃ z, a = S.add z S.one) ?_ ?_ ?_ a
  · intro a; simp [Sat_orF, Sat_exF, Sat, Term.eval, asg, Function.update]
  · exact Or.inl rfl
  · intro a _; exact Or.inr ⟨a, rfl⟩

/-- the order of PA: `x < y ↔ ∃ z, x + (z+1) = y` (axiom Q7 of `IsModelPA`). -/
lemma trich' : ∀ x y, (∃ z, S.add x (S.add z S.one) = y) ∨ x = y ∨ (∃ z, S.add y (S.add z S.one) = x) := by
  intro x y
  have : Std.Associative S.add := ⟨add_assoc' h⟩
  have : Std.Commutative S.add := ⟨add_comm' h⟩
  refine ind_gen h.2.2.2.2.2.2.2 (orF (exF 3 (.eq (.add (.var 1) (.add (.var 3) .one)) (.var 0)))
    (orF (.eq (.var 1) (.var 0)) (exF 3 (.eq (.add (.var 0) (.add (.var 3) .one)) (.var 1)))))
    x x (fun y => (∃ z, S.add x (S.add z S.one) = y) ∨ x = y ∨ (∃ z, S.add y (S.add z S.one) = x)) ?_ ?_ ?_ y
  · intro a; simp [Sat_orF, Sat_exF, Sat, Term.eval, asg, Function.update]
  · rcases pred' h x with hx | ⟨z, hz⟩
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨z, by rw [zero_add' h, hz]⟩)
  · intro a ha
    rcases ha with ⟨z, hz⟩ | hx | ⟨z, hz⟩
    · refine Or.inl ⟨S.add z S.one, ?_⟩
      rw [h.2.2.2.1 x (S.add z S.one), hz]
    · refine Or.inl ⟨S.zero, ?_⟩
      rw [zero_add' h, hx]
    · rcases pred' h z with hz0 | ⟨w, hw⟩
      · refine Or.inr (Or.inl ?_)
        rw [hz0, zero_add' h] at hz
        exact hz.symm
      · refine Or.inr (Or.inr ⟨w, ?_⟩)
        rw [← hz, hw]
        ac_rfl

lemma pam_of_model : PAm S := by
  have hA : Std.Associative S.add := ⟨add_assoc' h⟩
  have hC : Std.Commutative S.add := ⟨add_comm' h⟩
  have q7 := h.2.2.2.2.2.2.1
  have q1 := h.1
  refine ⟨add_assoc' h, add_comm' h, mul_assoc' h, mul_comm' h, mul_add' h,
    fun x => ⟨h.2.2.1 x, h.2.2.2.2.1 x⟩, mul_one' h, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x y z hxy hyz
    obtain ⟨a, ha⟩ := (q7 x y).1 hxy
    obtain ⟨b, hb⟩ := (q7 y z).1 hyz
    refine (q7 x z).2 ⟨S.add (S.add a S.one) b, ?_⟩
    rw [← hb, ← ha, h.2.2.2.1]
    ac_rfl
  · intro x hx
    obtain ⟨a, ha⟩ := (q7 x x).1 hx
    have : S.add x (S.add a S.one) = S.add x S.zero := by rw [ha, h.2.2.1]
    exact q1 a (add_cancel' h _ _ _ this)
  · intro x y
    rw [q7 x y, q7 y x]
    exact trich' h x y
  · intro x y z hxy
    obtain ⟨a, ha⟩ := (q7 x y).1 hxy
    refine (q7 _ _).2 ⟨a, ?_⟩
    rw [← ha]; ac_rfl
  · intro x y z hz hxy
    obtain ⟨k, hk⟩ := (q7 _ _).1 hz
    rw [zero_add' h] at hk
    obtain ⟨a, ha⟩ := (q7 x y).1 hxy
    refine (q7 _ _).2 ⟨S.add (S.mul (S.add a S.one) k) a, ?_⟩
    rw [← ha, ← hk, add_mul' h x (S.add a S.one) (S.add k S.one), h.2.2.2.2.2.1 (S.add a S.one) k,
      h.2.2.2.1]
    ac_rfl
  · intro x y hxy
    obtain ⟨a, ha⟩ := (q7 x y).1 hxy
    exact ⟨_, ha⟩
  · refine (q7 _ _).2 ⟨S.zero, ?_⟩
    rw [zero_add' h, zero_add' h]
  · intro a ha
    obtain ⟨k, hk⟩ := (q7 _ _).1 ha
    rw [zero_add' h] at hk
    rcases pred' h k with hk0 | ⟨w, hw⟩
    · right; rw [← hk, hk0, zero_add' h]
    · left
      refine (q7 _ _).2 ⟨w, ?_⟩
      rw [← hk, hw]
      ac_rfl
  · intro x
    rcases pred' h x with hx | ⟨w, hw⟩
    · exact Or.inr hx.symm
    · exact Or.inl ((q7 _ _).2 ⟨w, by rw [zero_add' h, hw]⟩)
end Facts


section Ind
variable {N : Type} [A.L.Structure N]

lemma realize_ind {n : ℕ} (φ : A.L.Formula (Fin n ⊕ Unit)) :
    N ⊨ A.inductionAxiom φ ↔ ∀ ys : Fin n → N,
      (φ.Realize (Sum.elim ys fun _ => (ofL N).zero) ∧
        ∀ x, φ.Realize (Sum.elim ys fun _ => x) →
          φ.Realize (Sum.elim ys fun _ => (ofL N).add x (ofL N).one)) →
      ∀ x, φ.Realize (Sum.elim ys fun _ => x) := by
  simp only [A.inductionAxiom, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_imp, Formula.realize_inf]
  simp only [Formula.Realize, BoundedFormula.realize_subst]
  have RZ : ∀ {α : Type} (φ : A.L.BoundedFormula α 0) (v v' : α → N), v = v' →
      (φ.Realize v default ↔ φ.Realize v' default) := by
    rintro α φ v v' rfl; rfl
  have e1 : ∀ (i : Fin n → N) (u : Unit → N),
      (fun a => Sum.elim ((fun a => Sum.elim (default : Empty → N) i a) ∘ Sum.inr) u a) =
        Sum.elim i (fun _ => u ()) := by
    intro i u; funext a; rcases a with a | ⟨⟩ <;> rfl
  have e2 : ∀ (i : Fin n → N),
      (fun a : Fin n ⊕ Unit => Term.realize ((fun a => Sum.elim (default : Empty → N) i a) ∘ Sum.inr)
        (Sum.elim Term.var (fun _ : Unit => (0 : A.L.Term (Fin n))) a)) =
        Sum.elim i (fun _ => (ofL N).zero) := by
    intro i; funext a; rcases a with a | ⟨⟩ <;> simp
  have e3 : ∀ (i : Fin n → N) (u : Unit → N),
      (fun a : Fin n ⊕ Unit => Term.realize (fun a => Sum.elim ((fun a => Sum.elim (default : Empty → N) i a) ∘ Sum.inr) u a)
        (Sum.elim (fun i => Term.var (Sum.inl i)) (fun _ : Unit => (Term.var (Sum.inr ()) : A.L.Term (Fin n ⊕ Unit)) + 1) a)) =
        Sum.elim i (fun _ => (ofL N).add (u ()) (ofL N).one) := by
    intro i u; funext a; rcases a with a | ⟨⟩ <;> simp
  constructor
  · intro h ys ⟨h0, hs⟩ x
    have := h ys ⟨(RZ _ _ _ (e2 ys)).2 h0, fun u hu => (RZ _ _ _ (e3 ys u)).2
      (hs (u ()) ((RZ _ _ _ (e1 ys u)).1 hu))⟩ (fun _ => x)
    exact (RZ _ _ _ (e1 ys _)).1 this
  · intro h ys ⟨h0, hs⟩ u
    exact (RZ _ _ _ (e1 ys u)).2 (h ys ⟨(RZ _ _ _ (e2 ys)).1 h0, fun x hx =>
      (RZ _ _ _ (e3 ys (fun _ => x))).1 (hs _ ((RZ _ _ _ (e1 ys _)).2 hx))⟩ (u ()))
end Ind
end Algebra
section Tr1
variable {N : Type} [A.L.Structure N]

def trT {α : Type} (e : α → ℕ) : A.L.Term α → B.Term
  | .var a => .var (e a)
  | .func (l := l) f ts =>
    match l, (f : A.Func l) with
    | _, A.Func.zero => B.Term.zero
    | _, A.Func.one => B.Term.one
    | _, A.Func.add => B.Term.add (trT e (ts 0)) (trT e (ts 1))
    | _, A.Func.mul => B.Term.mul (trT e (ts 0)) (trT e (ts 1))

lemma trT_eval {α : Type} (e : α → ℕ) (w : ℕ → N) (v : α → N) (hw : ∀ a, w (e a) = v a)
    (t : A.L.Term α) : (trT e t).eval (ofL N) w = t.realize v := by
  induction t with
  | var a => exact hw a
  | func f ts ih =>
    cases f
    · simp only [trT, Term.eval, Term.realize]
      exact congrArg _ (funext fun i => i.elim0)
    · simp only [trT, Term.eval, Term.realize]
      exact congrArg _ (funext fun i => i.elim0)
    · simp only [trT, Term.eval, Term.realize, ih]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    · simp only [trT, Term.eval, Term.realize, ih]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

def trF {α : Type} (e : α → ℕ) (base : ℕ) : ∀ {n}, A.L.BoundedFormula α n → B.Formula
  | _, .falsum => .falsum
  | _, .equal t s => .eq (trT (Sum.elim e (fun j : Fin _ => base + (j : ℕ))) t) (trT (Sum.elim e (fun j : Fin _ => base + (j : ℕ))) s)
  | _, .rel (l := l) R ts =>
    match l, (R : A.Rel l) with
    | _, A.Rel.lt => .lt (trT (Sum.elim e (fun j : Fin _ => base + (j : ℕ))) (ts 0)) (trT (Sum.elim e (fun j : Fin _ => base + (j : ℕ))) (ts 1))
  | _, .imp φ ψ => .imp (trF e base φ) (trF e base ψ)
  | n, .all φ => .all (base + n) (trF e base φ)

lemma trF_sat {α : Type} (e : α → ℕ) (base : ℕ) (he : ∀ a, e a < base) :
    ∀ {n} (φ : A.L.BoundedFormula α n) (w : ℕ → N) (v : α → N) (xs : Fin n → N),
      (∀ a, w (e a) = v a) → (∀ j : Fin n, w (base + (j : ℕ)) = xs j) →
      (Sat (ofL N) w (trF e base φ) ↔ φ.Realize v xs) := by
  intro n φ
  induction φ with
  | falsum => intro w v xs _ _; exact Iff.rfl
  | equal t s =>
    intro w v xs hw hb
    have hρ : ∀ x, w (Sum.elim e (fun j : Fin _ => base + (j : ℕ)) x) = Sum.elim v xs x := by
      rintro (a | j)
      · exact hw a
      · exact hb j
    simp only [trF, Sat, BoundedFormula.Realize, trT_eval _ w _ hρ]
  | rel R ts =>
    intro w v xs hw hb
    have hρ : ∀ x, w (Sum.elim e (fun j : Fin _ => base + (j : ℕ)) x) = Sum.elim v xs x := by
      rintro (a | j)
      · exact hw a
      · exact hb j
    rename_i l
    cases R
    simp only [trF, Sat, BoundedFormula.Realize, trT_eval _ w _ hρ]
    exact iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl)) |>.symm
  | imp φ ψ ihφ ihψ =>
    intro w v xs hw hb
    simp only [trF, Sat, BoundedFormula.Realize, ihφ w v xs hw hb, ihψ w v xs hw hb]
  | all φ ih =>
    rename_i n
    intro w v xs hw hb
    simp only [trF, Sat, BoundedFormula.Realize]
    refine forall_congr' fun m => ih _ v _ ?_ ?_
    · intro a
      rw [Function.update_of_ne]
      · exact hw a
      · have := he a; omega
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · rw [Function.update_of_ne (by have := k.2; simp; omega)]
        simpa [Fin.snoc_castSucc] using hb k

lemma ind_axiom_of_scheme (hI : InductionScheme (ofL N)) {n : ℕ} (φ : A.L.Formula (Fin n ⊕ Unit)) :
    N ⊨ A.inductionAxiom φ := by
  rw [realize_ind]
  rintro ys ⟨h0, hs⟩ x
  let e : Fin n ⊕ Unit → ℕ := Sum.elim (fun i => (i : ℕ)) (fun _ => n)
  let w0 : ℕ → N := fun j => if h : j < n then ys ⟨j, h⟩ else (ofL N).zero
  have key : ∀ a : N, (Sat (ofL N) (Function.update w0 n a) (trF e (n + 1) φ) ↔
      φ.Realize (Sum.elim ys fun _ => a)) := by
    intro a
    refine trF_sat e (n + 1) ?_ φ _ _ default ?_ (fun j => j.elim0)
    · rintro (i | ⟨⟩) <;> simp [e]
    · rintro (i | ⟨⟩)
      · have : (e (Sum.inl i)) ≠ n := by have := i.2; simp [e]; omega
        simp only [Function.update_of_ne this]
        simp [w0, e]
      · simp [e]
  have := hI (trF e (n + 1) φ) n w0 ((key _).2 h0)
    (fun a ha => (key _).2 (hs a ((key _).1 ha))) x
  exact (key x).1 this
end Tr1

section Tr2
variable {N : Type} [A.L.Structure N]

def vR (K i : ℕ) : Fin (K + 1) := Fin.ofNat (K + 1) i

def trT2 (K : ℕ) : B.Term → A.L.Term (Fin (K + 1) ⊕ Fin 0)
  | .var i => .var (Sum.inl (vR K i))
  | .zero => 0
  | .one => 1
  | .add t s => trT2 K t + trT2 K s
  | .mul t s => trT2 K t * trT2 K s

def trF2 (K : ℕ) : B.Formula → A.L.Formula (Fin (K + 1))
  | .eq t s => Term.bdEqual (trT2 K t) (trT2 K s)
  | .lt t s => A.lt (trT2 K t) (trT2 K s)
  | .falsum => ⊥
  | .imp φ ψ => (trF2 K φ).imp (trF2 K ψ)
  | .all i φ => BoundedFormula.all (BoundedFormula.relabel (n := 1) (k := 0) (fun j => if j = vR K i then Sum.inr 0 else Sum.inl j) (trF2 K φ))

def BdT (K : ℕ) : B.Term → Prop
  | .var i => i ≤ K
  | .zero => True
  | .one => True
  | .add t s => BdT K t ∧ BdT K s
  | .mul t s => BdT K t ∧ BdT K s

def BdF (K : ℕ) : B.Formula → Prop
  | .eq t s => BdT K t ∧ BdT K s
  | .lt t s => BdT K t ∧ BdT K s
  | .falsum => True
  | .imp φ ψ => BdF K φ ∧ BdF K ψ
  | .all i φ => i ≤ K ∧ BdF K φ

lemma vR_val {K i : ℕ} (h : i ≤ K) : ((vR K i : Fin (K + 1)) : ℕ) = i := by
  simp [vR]; omega

lemma trT2_realize (K : ℕ) (w : ℕ → N) (xs : Fin 0 → N) :
    ∀ t : B.Term, BdT K t →
      (trT2 K t).realize (Sum.elim (fun j : Fin (K + 1) => w j) xs) = t.eval (ofL N) w := by
  intro t
  induction t with
  | var i => intro h; simp [trT2, Term.eval, vR_val h]
  | zero => intro _; simp [trT2, Term.eval]
  | one => intro _; simp [trT2, Term.eval]
  | add t s iht ihs => intro h; simp [trT2, Term.eval, iht h.1, ihs h.2]
  | mul t s iht ihs => intro h; simp [trT2, Term.eval, iht h.1, ihs h.2]

lemma trF2_sat (K : ℕ) :
    ∀ (φ : B.Formula) (w : ℕ → N), BdF K φ →
      ((trF2 K φ).Realize (fun j : Fin (K + 1) => w j) ↔ Sat (ofL N) w φ) := by
  intro φ
  induction φ with
  | eq t s =>
    intro w h
    simp only [trF2, Formula.Realize, BoundedFormula.realize_bdEqual, Sat]
    rw [trT2_realize K w default t h.1, trT2_realize K w default s h.2]
  | lt t s =>
    intro w h
    simp only [trF2, Formula.Realize, Sat]
    rw [rlt, trT2_realize K w default t h.1, trT2_realize K w default s h.2]
  | falsum => intro w _; simp [trF2, Sat]
  | imp φ ψ ihφ ihψ =>
    intro w h
    simp only [trF2, Formula.Realize, Sat]
    show (BoundedFormula.Realize _ _ _ → BoundedFormula.Realize _ _ _) ↔ _
    exact imp_congr (ihφ w h.1) (ihψ w h.2)
  | all i φ ih =>
    intro w h
    simp only [trF2, Formula.Realize, Sat, BoundedFormula.realize_all, BoundedFormula.realize_relabel]
    refine forall_congr' fun m => ?_
    rw [← ih (Function.update w i m) h.2]
    refine iff_of_eq (congrArg₂ _ ?_ (Subsingleton.elim _ _))
    funext j
    by_cases hj : j = vR K i
    · subst hj
      simp only [Function.comp, ite_true, Sum.elim_inr, vR_val h.1, Function.update_self]
      rfl
    · have hne : (j : ℕ) ≠ i := fun e => hj (Fin.ext (by rw [e, vR_val h.1]))
      simp only [Function.comp, hj, ite_false, Sum.elim_inl, Function.update_of_ne hne]

lemma BdT_mono {K K' : ℕ} (hK : K ≤ K') : ∀ t, BdT K t → BdT K' t := by
  intro t; induction t with
  | var i => intro h; exact le_trans h hK
  | zero => intro _; trivial
  | one => intro _; trivial
  | add t s iht ihs => exact fun h => ⟨iht h.1, ihs h.2⟩
  | mul t s iht ihs => exact fun h => ⟨iht h.1, ihs h.2⟩

lemma BdF_mono {K K' : ℕ} (hK : K ≤ K') : ∀ φ, BdF K φ → BdF K' φ := by
  intro φ; induction φ with
  | eq t s => exact fun h => ⟨BdT_mono hK _ h.1, BdT_mono hK _ h.2⟩
  | lt t s => exact fun h => ⟨BdT_mono hK _ h.1, BdT_mono hK _ h.2⟩
  | falsum => intro _; trivial
  | imp φ ψ ihφ ihψ => exact fun h => ⟨ihφ h.1, ihψ h.2⟩
  | all i φ ih => exact fun h => ⟨le_trans h.1 hK, ih h.2⟩

lemma exists_BdT : ∀ t : B.Term, ∃ K, BdT K t := by
  intro t; induction t with
  | var i => exact ⟨i, le_rfl⟩
  | zero => exact ⟨0, trivial⟩
  | one => exact ⟨0, trivial⟩
  | add t s iht ihs =>
    obtain ⟨K, hK⟩ := iht; obtain ⟨K', hK'⟩ := ihs
    exact ⟨max K K', BdT_mono (le_max_left _ _) _ hK, BdT_mono (le_max_right _ _) _ hK'⟩
  | mul t s iht ihs =>
    obtain ⟨K, hK⟩ := iht; obtain ⟨K', hK'⟩ := ihs
    exact ⟨max K K', BdT_mono (le_max_left _ _) _ hK, BdT_mono (le_max_right _ _) _ hK'⟩

lemma exists_BdF : ∀ φ : B.Formula, ∃ K, BdF K φ := by
  intro φ; induction φ with
  | eq t s =>
    obtain ⟨K, hK⟩ := exists_BdT t; obtain ⟨K', hK'⟩ := exists_BdT s
    exact ⟨max K K', BdT_mono (le_max_left _ _) _ hK, BdT_mono (le_max_right _ _) _ hK'⟩
  | lt t s =>
    obtain ⟨K, hK⟩ := exists_BdT t; obtain ⟨K', hK'⟩ := exists_BdT s
    exact ⟨max K K', BdT_mono (le_max_left _ _) _ hK, BdT_mono (le_max_right _ _) _ hK'⟩
  | falsum => exact ⟨0, trivial⟩
  | imp φ ψ ihφ ihψ =>
    obtain ⟨K, hK⟩ := ihφ; obtain ⟨K', hK'⟩ := ihψ
    exact ⟨max K K', BdF_mono (le_max_left _ _) _ hK, BdF_mono (le_max_right _ _) _ hK'⟩
  | all i φ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨max K i, le_max_right _ _, BdF_mono (le_max_left _ _) _ hK⟩

lemma scheme_of_PA (hPA : N ⊨ A.PA) : InductionScheme (ofL N) := by
  intro φ i v h0 hs a
  obtain ⟨K0, hK0⟩ := exists_BdF φ
  set K := max K0 i with hKdef
  have hK : BdF K φ := BdF_mono (le_max_left _ _) _ hK0
  have hi : i ≤ K := le_max_right _ _
  have hax : N ⊨ A.inductionAxiom
      ((trF2 K φ).relabel (fun j => if j = vR K i then Sum.inr () else Sum.inl j) :
        A.L.Formula (Fin (K + 1) ⊕ Unit)) :=
    hPA.realize_of_mem _ (Or.inr ⟨K + 1, _, rfl⟩)
  rw [realize_ind] at hax
  have key : ∀ b : N, (((trF2 K φ).relabel (fun j => if j = vR K i then Sum.inr () else Sum.inl j) :
        A.L.Formula (Fin (K + 1) ⊕ Unit)).Realize (Sum.elim (fun j : Fin (K + 1) => v j) fun _ => b) ↔
        Sat (ofL N) (Function.update v i b) φ) := by
    intro b
    rw [Formula.realize_relabel, ← trF2_sat K φ _ hK]
    refine iff_of_eq (congrArg _ ?_)
    funext j
    by_cases hj : j = vR K i
    · subst hj
      simp [vR_val hi]
    · have hne : (j : ℕ) ≠ i := fun e => hj (Fin.ext (by rw [e, vR_val hi]))
      simp [hj, Function.update_of_ne hne]
  have := hax (fun j => v j) ⟨(key _).2 h0, fun x hx => (key _).2 (hs x ((key _).1 hx))⟩ a
  exact (key a).1 this

lemma model_of_PAm {S : Str N} (hS : PAm S) (hI : InductionScheme S) : IsModelPA S := by
  obtain ⟨as, ac, ms, mc, dist, a0, m1, tr, irr, tri, mono, mmono, ex, ⟨l01, one_le⟩, zle⟩ := hS
  have z1 : S.add S.zero S.one = S.one := by rw [ac, (a0 _).1]
  have q1 : ∀ x, S.add x S.one ≠ S.zero := by
    intro x hx
    have h1 := mono S.zero S.one x l01
    rw [ac S.one x, hx, ac S.zero x, (a0 x).1] at h1
    rcases zle x with h | h
    · exact irr _ (tr _ _ _ h h1)
    · rw [← h] at h1; exact irr _ h1
  refine ⟨q1, ?_, fun x => (a0 x).1, fun x y => (as x y S.one).symm, fun x => (a0 x).2, ?_, ?_, hI⟩
  · intro x y hxy
    rcases tri x y with h | h | h
    · have := mono x y S.one h; rw [hxy] at this; exact (irr _ this).elim
    · exact h
    · have := mono y x S.one h; rw [hxy] at this; exact (irr _ this).elim
  · intro x y
    rw [dist, m1]
  · intro x y
    constructor
    · intro hxy
      obtain ⟨z0, hz0⟩ := ex x y hxy
      rcases zle z0 with h | h
      · rcases one_le z0 h with h' | h'
        · obtain ⟨u, hu⟩ := ex _ _ h'
          exact ⟨u, by rw [ac u, hu, hz0]⟩
        · exact ⟨S.zero, by rw [z1, h', hz0]⟩
      · rw [← h, (a0 x).1] at hz0
        rw [hz0] at hxy; exact (irr _ hxy).elim
    · rintro ⟨z, hz⟩
      rcases zle (S.add z S.one) with h | h
      · have := mono _ _ x h
        rw [ac S.zero x, (a0 x).1, ac _ x, hz] at this
        exact this
      · exact (q1 z h.symm).elim
end Tr2


section Final
variable {N : Type} [A.L.Structure N]

lemma model_iff : N ⊨ A.PA ↔ IsModelPA (ofL N) := by
  constructor
  · intro hPA
    have hm : N ⊨ A.PAminus := hPA.mono (Set.subset_union_left)
    exact model_of_PAm ((pam).1 hm) (scheme_of_PA hPA)
  · intro h
    have hm : N ⊨ A.PAminus := pam.2 (pam_of_model h)
    refine (Theory.model_iff _).2 fun σ hσ => ?_
    rcases hσ with hσ | ⟨n, φ, rfl⟩
    · exact (Theory.model_iff _).1 hm σ hσ
    · exact ind_axiom_of_scheme h.2.2.2.2.2.2.2 φ


lemma fm0 {M : Type} [A.L.Structure M] (f : A.L.Functions 0) (xs : Fin 0 → M) :
    Structure.funMap f xs = Structure.funMap f default :=
  congrArg _ (funext fun i => i.elim0)

lemma fm2 {M : Type} [A.L.Structure M] (f : A.L.Functions 2) (xs : Fin 2 → M) :
    Structure.funMap f xs = Structure.funMap f ![xs 0, xs 1] :=
  congrArg _ (funext fun i => by fin_cases i <;> rfl)

lemma rm2 {M : Type} [A.L.Structure M] (r : A.L.Relations 2) (xs : Fin 2 → M) :
    Structure.RelMap r xs = Structure.RelMap r ![xs 0, xs 1] :=
  congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- An `L`-isomorphism is a `B`-isomorphism of the associated structures. -/
def isoOfEquiv {M M' : Type} [A.L.Structure M] [A.L.Structure M'] (e : M ≃[A.L] M') :
    Iso (ofL M) (ofL M') where
  toEquiv := e.toEquiv
  map_zero := (e.map_fun (A.Func.zero : A.L.Functions 0) default).trans (fm0 _ _)
  map_one := (e.map_fun (A.Func.one : A.L.Functions 0) default).trans (fm0 _ _)
  map_add := fun x y => (e.map_fun (A.Func.add : A.L.Functions 2) ![x, y]).trans (fm2 _ _)
  map_mul := fun x y => (e.map_fun (A.Func.mul : A.L.Functions 2) ![x, y]).trans (fm2 _ _)
  map_lt := fun x y => by
    have := e.map_rel (A.Rel.lt : A.L.Relations 2) ![x, y]
    exact this.symm.trans (iff_of_eq (rm2 _ _))


/-- A `B`-isomorphism of the associated structures is an `L`-isomorphism. -/
def equivOfIso {M M' : Type} [A.L.Structure M] [A.L.Structure M'] (i : Iso (ofL M) (ofL M')) :
    M ≃[A.L] M' where
  toEquiv := i.toEquiv
  map_fun' := by
    intro n f x
    cases f
    · exact (congrArg i.toEquiv (fm0 (A.Func.zero : A.L.Functions 0) x)).trans
        (i.map_zero.trans (fm0 (A.Func.zero : A.L.Functions 0) (i.toEquiv ∘ x)).symm)
    · exact (congrArg i.toEquiv (fm0 (A.Func.one : A.L.Functions 0) x)).trans
        (i.map_one.trans (fm0 (A.Func.one : A.L.Functions 0) (i.toEquiv ∘ x)).symm)
    · exact (congrArg i.toEquiv (fm2 (A.Func.add : A.L.Functions 2) x)).trans
        ((i.map_add _ _).trans (fm2 (A.Func.add : A.L.Functions 2) (i.toEquiv ∘ x)).symm)
    · exact (congrArg i.toEquiv (fm2 (A.Func.mul : A.L.Functions 2) x)).trans
        ((i.map_mul _ _).trans (fm2 (A.Func.mul : A.L.Functions 2) (i.toEquiv ∘ x)).symm)
  map_rel' := by
    intro n r x
    cases r
    exact (iff_of_eq (rm2 (A.Rel.lt : A.L.Relations 2) (i.toEquiv ∘ x))).trans
      ((i.map_lt _ _).symm.trans (iff_of_eq (rm2 (A.Rel.lt : A.L.Relations 2) x).symm))

end Final

end TuriMath.TennenbaumTheorem.Equiv

namespace TuriMath.TennenbaumTheorem
open FirstOrder Language TuriMath.TennenbaumTheorem.Equiv TuriMath.TennenbaumTheorem.B

/-- **Equivalence of statements A and B.** Each direction takes the other statement as hypothesis
and applies it to the corresponding structure on `ℕ`, using that `IsModelPA` (B) and `⊨ PA` (A)
agree (`model_iff`) and that `≃[L]` and `Iso` correspond (`isoOfEquiv`, `equivOfIso`). -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA add mul lt n₀ n₁ c₁ c₂ ⟨f, cf, hf⟩ hM
    have hPA : @Theory.Model A.L ℕ (A.mkStructure n₀ n₁ add mul lt) A.PA :=
      @model_iff ℕ (A.mkStructure n₀ n₁ add mul lt) |>.2 hM
    by_contra hn
    refine @hA ℕ (A.mkStructure n₀ n₁ add mul lt) hPA inferInstance
      (fun ⟨e⟩ => hn ⟨@isoOfEquiv ℕ ℕ (A.mkStructure n₀ n₁ add mul lt) A.stdModel
        (@Language.Equiv.symm A.L ℕ ℕ A.stdModel (A.mkStructure n₀ n₁ add mul lt) e)⟩) ?_
    refine ⟨add, mul, lt, n₀, n₁, c₁, c₂, ?_, ⟨@Language.Equiv.refl A.L ℕ (A.mkStructure n₀ n₁ add mul lt)⟩⟩
    refine ComputablePred.computable_iff.2 ⟨fun p => f p.1 p.2, cf, ?_⟩
    funext p
    exact propext (hf p.1 p.2)
  · intro hB M _ hM _ hns ⟨add, mul, lt, n₀, n₁, c₁, c₂, c₃, ⟨e⟩⟩
    letI I : A.L.Structure ℕ := A.mkStructure n₀ n₁ add mul lt
    haveI : M ⊨ A.PA := hM
    have hN : ℕ ⊨ A.PA := StrongHomClass.theory_model (T := A.PA) e.symm
    have hMod : IsModelPA (⟨n₀, n₁, add, mul, lt⟩ : Str ℕ) := model_iff.1 hN
    obtain ⟨f, cf, hf⟩ := ComputablePred.computable_iff.1 c₃
    obtain ⟨i⟩ := hB add mul lt n₀ n₁ c₁ c₂
      ⟨fun a b => f (a, b), cf, fun a b => iff_of_eq (congrFun hf (a, b))⟩ hMod
    exact hns ⟨@Language.Equiv.comp A.L ℕ ℕ A.stdModel I M _ e
      (@Language.Equiv.symm A.L ℕ ℕ I A.stdModel (@equivOfIso ℕ ℕ I A.stdModel i))⟩

end TuriMath.TennenbaumTheorem
