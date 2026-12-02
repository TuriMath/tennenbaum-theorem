import Theorems.TennenbaumTheorem.Equiv

/-!
# Definable predicates on assignments (statement-B formulas)

`DfA S R` : the predicate `R` on assignments `ℕ → N` is defined by some formula of statement B's
language. Closure lemmas: connectives, quantifiers, injective renaming of variables, atoms.
-/

namespace TuriMath.TennenbaumTheorem.Df

open TuriMath.TennenbaumTheorem.B TuriMath.TennenbaumTheorem.Equiv

variable {N : Type} (S : Str N)

/-- Rename the variables of a term. -/
def rnT (ρ : ℕ → ℕ) : Term → Term
  | .var i => .var (ρ i)
  | .zero => .zero
  | .one => .one
  | .add t s => .add (rnT ρ t) (rnT ρ s)
  | .mul t s => .mul (rnT ρ t) (rnT ρ s)

/-- Rename all (free and bound) variables of a formula. -/
def rnF (ρ : ℕ → ℕ) : Formula → Formula
  | .eq t s => .eq (rnT ρ t) (rnT ρ s)
  | .lt t s => .lt (rnT ρ t) (rnT ρ s)
  | .falsum => .falsum
  | .imp φ ψ => .imp (rnF ρ φ) (rnF ρ ψ)
  | .all i φ => .all (ρ i) (rnF ρ φ)

lemma eval_rename (ρ : ℕ → ℕ) (w : ℕ → N) : ∀ t : Term,
    (rnT ρ t).eval S w = t.eval S (w ∘ ρ) := by
  intro t; induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t s iht ihs => simp [rnT, Term.eval, iht, ihs]
  | mul t s iht ihs => simp [rnT, Term.eval, iht, ihs]

lemma sat_rename {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) :
    ∀ (φ : Formula) (w : ℕ → N), Sat S w (rnF ρ φ) ↔ Sat S (w ∘ ρ) φ := by
  intro φ; induction φ with
  | eq t s => intro w; simp only [rnF, Sat, eval_rename]
  | lt t s => intro w; simp only [rnF, Sat, eval_rename]
  | falsum => intro w; rfl
  | imp φ ψ ihφ ihψ => intro w; simp only [rnF, Sat, ihφ, ihψ]
  | all i φ ih =>
    intro w
    simp only [rnF, Sat, ih]
    refine forall_congr' fun a => ?_
    rw [Function.update_comp_eq_of_injective _ hρ]

/-- `R` is definable by a formula (with parameters in the assignment). -/
def DfA (R : (ℕ → N) → Prop) : Prop := ∃ φ : Formula, ∀ v, R v ↔ Sat S v φ

variable {S}

lemma DfA.not {R : (ℕ → N) → Prop} (h : DfA S R) : DfA S (fun v => ¬ R v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨notF φ, fun v => by show ¬ R v ↔ ¬ Sat S v φ; rw [hφ v]⟩

lemma DfA.imp {R Q : (ℕ → N) → Prop} (h : DfA S R) (h' : DfA S Q) :
    DfA S (fun v => R v → Q v) := by
  obtain ⟨φ, hφ⟩ := h; obtain ⟨ψ, hψ⟩ := h'
  exact ⟨.imp φ ψ, fun v => by show (R v → Q v) ↔ (Sat S v φ → Sat S v ψ); rw [hφ v, hψ v]⟩

lemma DfA.and {R Q : (ℕ → N) → Prop} (h : DfA S R) (h' : DfA S Q) :
    DfA S (fun v => R v ∧ Q v) := by
  obtain ⟨φ, hφ⟩ := h; obtain ⟨ψ, hψ⟩ := h'
  refine ⟨notF (.imp φ (notF ψ)), fun v => ?_⟩
  show R v ∧ Q v ↔ _
  simp only [Sat_notF, Sat, hφ v, hψ v]
  tauto

lemma DfA.or {R Q : (ℕ → N) → Prop} (h : DfA S R) (h' : DfA S Q) :
    DfA S (fun v => R v ∨ Q v) := by
  obtain ⟨φ, hφ⟩ := h; obtain ⟨ψ, hψ⟩ := h'
  refine ⟨orF φ ψ, fun v => ?_⟩
  show R v ∨ Q v ↔ _
  rw [Sat_orF, hφ v, hψ v]

lemma DfA.iff {R Q : (ℕ → N) → Prop} (h : DfA S R) (h' : DfA S Q) :
    DfA S (fun v => R v ↔ Q v) := by
  have := (h.imp h').and (h'.imp h)
  exact ⟨this.choose, fun v => by rw [← this.choose_spec v]; exact iff_iff_implies_and_implies⟩

lemma DfA.all (i : ℕ) {R : (ℕ → N) → Prop} (h : DfA S R) :
    DfA S (fun v => ∀ a, R (Function.update v i a)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.all i φ, fun v => by simp only [Sat, hφ]⟩

lemma DfA.ex (i : ℕ) {R : (ℕ → N) → Prop} (h : DfA S R) :
    DfA S (fun v => ∃ a, R (Function.update v i a)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨exF i φ, fun v => by rw [Sat_exF]; simp only [hφ]⟩

lemma DfA.rename {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) {R : (ℕ → N) → Prop} (h : DfA S R) :
    DfA S (fun v => R (v ∘ ρ)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨rnF ρ φ, fun v => by show R (v ∘ ρ) ↔ _; rw [sat_rename S hρ, hφ]⟩

lemma DfA.const (P : Prop) : DfA (S := S) (fun _ => P) := by
  by_cases h : P
  · exact ⟨notF .falsum, fun v => by simp [h, Sat_notF, Sat]⟩
  · exact ⟨.falsum, fun v => by simp [h, Sat]⟩

lemma DfA.atom_eq (i j : ℕ) : DfA S (fun v => v i = v j) :=
  ⟨.eq (.var i) (.var j), fun v => Iff.rfl⟩
lemma DfA.atom_zero (i : ℕ) : DfA S (fun v => v i = S.zero) :=
  ⟨.eq (.var i) .zero, fun v => Iff.rfl⟩
lemma DfA.atom_one (i : ℕ) : DfA S (fun v => v i = S.one) :=
  ⟨.eq (.var i) .one, fun v => Iff.rfl⟩
lemma DfA.atom_add (i j k : ℕ) : DfA S (fun v => v i = S.add (v j) (v k)) :=
  ⟨.eq (.var i) (.add (.var j) (.var k)), fun v => Iff.rfl⟩
lemma DfA.atom_mul (i j k : ℕ) : DfA S (fun v => v i = S.mul (v j) (v k)) :=
  ⟨.eq (.var i) (.mul (.var j) (.var k)), fun v => Iff.rfl⟩
lemma DfA.atom_lt (i j : ℕ) : DfA S (fun v => S.lt (v i) (v j)) :=
  ⟨.lt (.var i) (.var j), fun v => Iff.rfl⟩

end TuriMath.TennenbaumTheorem.Df
