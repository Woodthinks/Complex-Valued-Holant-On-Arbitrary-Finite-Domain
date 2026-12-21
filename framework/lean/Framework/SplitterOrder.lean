import Framework.WordWeights

/-! Order two copies of a word as equality vertices. The input letters occupy the first ports and an arbitrary ordered partition of the output letters occupies the second ports. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D P : Type} {m : ℕ} (F : Alphabet D) (j : Fin m)
variable (b : P → Fin m) (e : Place j ≃ Letters b)

def dual : Unit ⊕ P → Fin m := Sum.elim (fun _ => j) b

def twice : Place j ⊕ Place j ≃ Letters (dual j b) :=
  (Equiv.sumCongr (Equiv.uniqueSigma (fun _ : Unit => Place j)).symm e).trans
    (Equiv.sumSigmaDistrib (fun p => Place (dual j b p))).symm

theorem first (i : Place j) : twice j b e (.inl i)=⟨.inl (),i⟩ := rfl

theorem rest (i : Place j) : twice j b e (.inr i)=⟨.inr (e i).1,(e i).2⟩ := rfl

def crossing : Slots F.degree (fun _ : Place j => none) ≃ Letters (dual j b) :=
  (Equiv.sigmaEquivProd (Place j) (Fin 2)).trans
    ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv).trans
      ((pair (Place j)).symm.trans (twice j b e)))

theorem up (i : Place j) : crossing F j b e ⟨i,(0:Fin 2)⟩=⟨.inl (),i⟩ := rfl
theorem down (i : Place j) : crossing F j b e ⟨i,(1:Fin 2)⟩=⟨.inr (e i).1,(e i).2⟩ := rfl

def splitter [Fintype P] : Box F m where
  positions := Unit ⊕ P
  lengths := dual j b
  vertices := j.val+1
  nodes := fun _ => none
  wiring := crossing F j b e

end Holant.Framework.Packing
