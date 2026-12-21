import Framework.MatrixList

/-! Projective systems on all finite ordered boundaries. The sets are represented by their full inverse images in the vector spaces, including the zero tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems
open Matrix

abbrev Table (D A : Type) := (A → D) → ℂ
abbrev Data (D : Type) := (A : Type) → [Fintype A] → Set (Table D A)

variable {D A B : Type} [Fintype D] [DecidableEq D]

def product (f : Table D A) (g : Table D B) : Table D (A ⊕ B) :=
  fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)

def contract (f : Table D (Bool ⊕ B)) : Table D B :=
  fun x => ∑ z, f (Sum.elim (fun _ => z) x)

def toTable (M : Matrix D D ℂ) : Table D Bool := fun x => M (x false) (x true)

structure Closed (C : Data D) : Prop where
  zero (A : Type) [Fintype A] : 0 ∈ C A
  one : 1 ∈ C Empty
  wire : toTable 1 ∈ C Bool
  scale {A : Type} [Fintype A] {f : Table D A} (c : ℂ) : f ∈ C A → c • f ∈ C A
  rename {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) {f : Table D A} :
    f ∈ C A → (fun x => f (x ∘ e)) ∈ C B
  times {A B : Type} [Fintype A] [Fintype B] {f : Table D A} {g : Table D B} :
    f ∈ C A → g ∈ C B → product f g ∈ C (A ⊕ B)
  close {B : Type} [Fintype B] {f : Table D (Bool ⊕ B)} :
    f ∈ C (Bool ⊕ B) → contract f ∈ C B

abbrev System (D : Type) [Fintype D] [DecidableEq D] := {C : Data D // Closed C}

def generated (X : Data D) : System D where
  val A _ := {f | ∀ C : System D, X≤C.val → f ∈ C.val A}
  property := {
    zero := fun A _ C _ => C.property.zero A
    one := fun C _ => C.property.one
    wire := fun C _ => C.property.wire
    scale := fun z h C u => C.property.scale z (h C u)
    rename := fun e _ h C u => C.property.rename e (h C u)
    times := fun a b C u => C.property.times (a C u) (b C u)
    close := fun h C u => C.property.close (h C u) }

theorem subset (X : Data D) : X ≤ (generated X).val :=
  fun A _ _ h _ u => u A _ h

theorem minimal {X : Data D} {C : System D} : generated X ≤ C ↔ X ≤ C.val :=
  ⟨fun h => le_trans (subset X) (show (generated X).val ≤ C.val from h),
    fun h _ _ _ k => k C h⟩

def through (h : ℕ) (C : System D) : Data D :=
  fun A _ => {f | Fintype.card A ≤ h ∧ f ∈ C.val A}

def P (h : ℕ) (C : System D) : System D := generated (through h C)

variable {C E : System D} {h j : ℕ}

theorem through_le (C : System D) (h) : through h C ≤ C.val := fun _ _ _ k => k.2

theorem below (h) (C : System D) : P h C ≤ C := minimal.mpr (through_le C h)

theorem through_mono (d : C ≤ E) (u : h≤j) : through h C ≤ through j E :=
  fun A _ _ k => ⟨k.1.trans u,d A _ k.2⟩

theorem recover (h) (C : System D) : through h (P h C)=through h C :=
  le_antisymm (through_mono (below h C) le_rfl)
    (fun A _ _ k => ⟨k.1,subset (through h C) A _ k⟩)

theorem section_le : P h C ≤ E ↔ through h C ≤ through h E :=
  minimal.trans ⟨fun u A _ _ k => ⟨k.1,u A _ k⟩,fun u => le_trans u (through_le E _)⟩

end Holant.Framework.Systems
