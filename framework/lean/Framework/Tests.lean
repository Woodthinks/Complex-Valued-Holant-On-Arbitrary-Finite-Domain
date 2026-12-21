import Framework.Context

/-! A grammar for connected branching tests. An alphabet of tests can
include every connected branching graph, with all ordered incidences. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Visible
open Matrix Bond

variable {I A : Type} {r : I → ℕ}

/-- The closed incidence at each named test. Its edge set can be empty. -/
structure Tests (r : I → ℕ) (A : Type) where
  vertices : A → ℕ
  edges : A → ℕ
  net : (a : A) → Wiring r (Fin (vertices a)) (Fin (edges a)) Empty

/-- A marked cut with recursively inserted matrices. The zero, addition
and scalar constructors denote formal linear tests, not individual gadgets. -/
inductive Term (T : Tests r A) where
  | zero
  | add (u v : Term T)
  | scale (z : ℂ) (u : Term T)
  | chain (u v : Term T)
  | turn (u : Term T)
  | openAt (a : A) (e : Fin (T.edges a)) (used : Fin (T.edges a) → Bool)
      (child : Fin (T.edges a) → Term T)

variable {T : Tests r A} {D : Type} [Fintype D] [DecidableEq D]
variable (f : (i : I) → (Fin (r i) → D) → ℂ)

def Term.read : Term T → Matrix D D ℂ
  | .zero => 0
  | .add u v => u.read + v.read
  | .scale z u => z • u.read
  | .chain u v => u.read * v.read
  | .turn u => (u.read)ᵀ
  | .openAt a e used child =>
      cut (weight (T.net a) f) (fun i => if used i then (child i).read else 1) e

def ideal (T : Tests r A) : Submodule ℂ (Matrix D D ℂ) where
  carrier := Set.range (Term.read (T := T) f)
  zero_mem' := ⟨.zero,by rw [Term.read]⟩
  add_mem' := by
    rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨.add u v,by rw [Term.read]⟩
  smul_mem' := by
    rintro z x ⟨u,rfl⟩
    exact ⟨.scale z u,by rw [Term.read]⟩

theorem Term.mem (u : Term T) : u.read f ∈ ideal f T := ⟨u,rfl⟩

theorem ideal_eq_span : ideal f T = space (Term.read (T := T) f) := by
  exact (Submodule.span_eq (ideal f T)).symm

theorem ideal_mul : ClosedMul (ideal f T) := by
  rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩
  exact ⟨.chain u v,by rw [Term.read]⟩

theorem ideal_transpose : ∀ x ∈ ideal f T, xᵀ ∈ ideal f T := by
  rintro x ⟨u,rfl⟩
  exact ⟨.turn u,by rw [Term.read]⟩

theorem ideal_stable (a : A) : Stable (weight (T.net a) f) (ideal f T) := by
  classical
  intro M h e
  have witness (i : Fin (T.edges a)) :
      ∃ u : Term T, (if M i = 1 then 1 else u.read f) = M i := by
    rcases h i with hi|⟨u,hu⟩
    · exact ⟨.zero, by rw [hi,ite_eq_left (by rfl)]⟩
    · exact ⟨u, by split <;> first | exact hu | exact Eq.symm (by assumption)⟩
  choose child hc using witness
  refine ⟨.openAt a e (fun i => decide (M i ≠ 1)) child,?_⟩
  rw [Term.read]
  congr 2
  funext i
  simpa only [decide_eq_true_eq, ne_eq,ite_not] using hc i

/-- It suffices to compare traces of single terms, since serial composition
already puts every double trace in that list. -/
def Equivalent {L : Type} [Fintype L] [DecidableEq L]
    (T : Tests r A) (g : (i : I) → (Fin (r i) → L) → ℂ) : Prop :=
  ∀ u : Term T, trace (u.read f) = trace (u.read g)

variable {L : Type} [Fintype L] [DecidableEq L]
variable {f} {g : (i : I) → (Fin (r i) → L) → ℂ}

theorem Equivalent.gram (h : Equivalent f T g) :
    SameData (Term.read (T := T) f) (Term.read (T := T) g) := by
  refine ⟨h,fun u v => ?_⟩
  simpa only [Term.read] using h (.chain u v)

theorem Equivalent.closed (h : Equivalent f T g) (a : A) (e : Fin (T.edges a)) :
    (T.net a).eval f Empty.elim = (T.net a).eval g Empty.elim := by
  rw [as_bonds,as_bonds (T.net a) g, close _ _ e,close _ (fun _ => (1 : Matrix L L ℂ)) e]
  simpa only [Term.read,Bool.false_eq_true, ↓reduceIte, one_mul]
    using h (.openAt a e (fun _ => false) (fun _ => .zero))

end Holant.Framework.Visible
