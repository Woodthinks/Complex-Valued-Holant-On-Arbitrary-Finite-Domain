import Holant.MachineFuseView

/-!
# Accumulating independent incidences of one chart

A partial product remembers the slot set already used. Its family
of physical matrices ignores every other label. The empty partial
product is the ambient identity.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Change
variable {I X : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {s : Finset I} {G : s → Type}
  (M : ∀ i : s, G i → Op (T i))

def fill (x : Config G) (j : I) : Op (T j) :=
  if w : j ∈ s then M ⟨j,w⟩ (x ⟨j,w⟩) else 1

def underlying (t : Finset s) := t.map (Function.Embedding.subtype (fun i => i ∈ s))

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (T i)] in
theorem underlying_mem (t : Finset s) (i : s) :
    i.val ∈ underlying t ↔ i ∈ t := by
  simp [underlying]

variable [Fintype X] [DecidableEq X] (V : Matrix X (Config T) ℂ)

def partialFamily (t : Finset s) (x : Config G) : Op X :=
  if t.Nonempty then expand V (kron (select (fill M x) (underlying t))) else 1

omit [Fintype X] [∀ i, Nonempty (T i)] in
theorem skip (t : Finset s) (i : s) (hi : i ∉ t) (x : Config G) (b : G i) :
    partialFamily M V t (Function.update x i b) = partialFamily M V t x := by
  have he : select (fill M (Function.update x i b)) (underlying t) =
      select (fill M x) (underlying t) := by
    funext j
    by_cases h : j ∈ s
    · by_cases w : (⟨j,h⟩ : s) = i
      · have e : j ∉ underlying t := fun g =>
          hi (w ▸ (underlying_mem t ⟨j,h⟩).mp g)
        simp [select,e]
      simp [select,fill,h,w]
    simp [select,fill,h]
  simp only [partialFamily,he]

theorem addition (hv : Vᴴ * V = 1) (t : Finset s) (i : s) (hi : i ∉ t) (x : Config G) :
    partialFamily M V (insert i t) x =
      Slot.action (chart V i.val) (M i (x i)) * partialFamily M V t x := by
  have e : underlying (insert i t) = insert i.val (underlying t) :=
    Finset.map_insert _ _ _
  have k : fill M x i.val = M i (x i) := by simp [fill,i.property]
  rw [partialFamily,ite_eq_left (Finset.insert_nonempty _ _),e,← k,one_action]
  by_cases g : t.Nonempty
  · rw [partialFamily,ite_eq_left g,expand_mul hv,adjoin _ ((underlying_mem t i).not.mpr hi)]
  · have ht := Finset.not_nonempty_iff_eq_empty.mp g
    subst t
    simp [partialFamily,underlying]

end Holant.Pauli.Slot.Hilbert
