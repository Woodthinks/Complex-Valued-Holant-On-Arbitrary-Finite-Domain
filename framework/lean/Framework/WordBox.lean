import Framework.BlockLengths

/-! A packed label consists of a finite list of original vertices and an ordering of their individual slots into nonempty words. A weight is zero whenever an incident word has the wrong length. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D P : Type} {m : ℕ}

def write (b : P → Fin m) (x : Letters b → D) (i : P) : Word D m :=
  ⟨b i,fun j => x ⟨i,j⟩⟩

theorem separate (b : P → Fin m) : Function.Injective (write b (D := D)) := by
  intro x y h
  funext z
  obtain ⟨i,j⟩ := z
  exact congrFun (eq_of_heq (Sigma.mk.inj (congrFun h i)).2) j

structure Box (F : Alphabet D) (m : ℕ) where
  positions : Type
  [finite : Fintype positions]
  lengths : positions → Fin m
  vertices : ℕ
  nodes : Fin vertices → F.Label
  wiring : Slots F.degree nodes ≃ Letters lengths

attribute [instance] Box.finite

namespace Box
variable {F : Alphabet D} (T : Box F m)

abbrev arity := Fintype.card T.positions
abbrev enum := Fintype.equivFin T.positions

def span (i : Fin T.arity) := T.lengths (T.enum.symm i)
def indices : Letters T.span ≃ Letters T.lengths :=
  Equiv.sigmaCongrLeft (β := fun i => Place (T.lengths i)) T.enum.symm

def pins := T.wiring.trans T.indices.symm

variable [DecidableEq D]
def raw (x : Letters T.lengths → D) : ℂ :=
  ∏ v, F.table (T.nodes v) (fun i => x (T.wiring ⟨v,i⟩))

def value : (T.positions → Word D m) → ℂ := Function.extend (write T.lengths) T.raw 0

def entry (x : Fin T.arity → Word D m) : ℂ := T.value (x ∘ T.enum)

theorem read (x : Letters T.lengths → D) :
    T.value (write T.lengths x)=T.raw x := (separate _).extend_apply _ _ _

theorem supported {y : T.positions → Word D m} (k : T.value y≠0) :
    y ∈ Set.range (write T.lengths) :=
  Classical.byContradiction fun t => k (Function.extend_apply' (f := write T.lengths) T.raw 0 y t)

theorem prescribed {y : Fin T.arity → Word D m} (k : T.entry y≠0) (i : Fin T.arity) :
    (y i).1=T.span i := by
  obtain ⟨x,h⟩ := T.supported k
  have t := congrFun h (T.enum.symm i)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at t
  exact congrArg Sigma.fst t.symm

end Box

end Holant.Framework.Packing
