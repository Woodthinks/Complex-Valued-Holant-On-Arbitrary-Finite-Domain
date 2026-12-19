import Holant.MachineCycleEmbedding
import Mathlib.Data.Finset.Sort

/-! Order the wires of a fibre by their formal wire numbers. This gives
the ordered embedding used by the path and trace comparison lemmas. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour

variable {X : Type} [Fintype X] {n : ℕ} (e : X ↪ Fin n)

private def wireImage : Finset (Fin n) := Finset.univ.map e

private theorem wireImage_card : (wireImage e).card = Fintype.card X := by
  simp [wireImage]

private def wireImageEquiv : X ≃ ↥(wireImage e) :=
  Equiv.ofBijective (fun x => ⟨e x,Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · intro x y h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨x,_,e⟩ := Finset.mem_map.mp hi
      exact ⟨x,Subtype.ext e⟩)

def orderedImage : Fin (Fintype.card X) ↪o Fin n :=
  (wireImage e).orderEmbOfFin (wireImage_card e)

def numberingOfEmbedding : X ≃ Fin (Fintype.card X) :=
  (wireImageEquiv e).trans ((wireImage e).orderIsoOfFin (wireImage_card e)).symm.toEquiv

@[simp] theorem orderedImage_numbering (x : X) :
    orderedImage e (numberingOfEmbedding e x) = e x := by
  let q := (wireImage e).orderIsoOfFin (wireImage_card e)
  exact congrArg Subtype.val (q.apply_symm_apply (wireImageEquiv e x))

@[simp] theorem orderedImage_end (x : X) (b : Bool) :
    End.onWires (orderedImage e) (numberingOfEmbedding e x,b) = (e x,b) := by
  exact Prod.ext (orderedImage_numbering e x) rfl

variable {C : Type} {I : C → Type} {w d : ℕ}

def formalAxisEmbedding (wire : C ≃ Fin w) (slot : ∀ c, I c ↪ Fin d) : (Σ c,I c) ↪ Fin (w*d) :=
  ⟨fun a => finProdFinEquiv (wire a.1,slot a.1 a.2),by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have eq := finProdFinEquiv.injective e
    have hab : a = b := wire.injective (congrArg Prod.fst eq)
    subst b
    exact congrArg (Sigma.mk a) ((slot a).injective (congrArg Prod.snd eq))⟩

theorem formalAxisEmbedding_read (wire : C ≃ Fin w) (slot : ∀ c, I c ↪ Fin d) (a : Σ c,I c) :
    finProdFinEquiv.symm (formalAxisEmbedding wire slot a) = (wire a.1,slot a.1 a.2) :=
  finProdFinEquiv.symm_apply_apply _

end Holant.Oracle.Tour
