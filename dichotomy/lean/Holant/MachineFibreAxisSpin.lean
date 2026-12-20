import Holant.ScalarCoverSlotOrdinal

/-! Embed each wire carrier in their disjoint union. The resulting row embedding is independent of the chosen retained-wire numbering. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)



abbrev AxisSpace := Σ e, B.axisCarrier x e

def axisSpin (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) : B.axisCarrier x e ↪ B.AxisSpace x :=
  ⟨Sigma.mk e,fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2⟩

def rowSpin (u : Ω × V) (i : W.Positions u.2) :
    W.Row u.2 (x u.1 u.2).val i ↪ B.AxisSpace x :=
  (B.axisRead edge x h u i).toEmbedding.trans (B.axisSpin x (B.axisPin edge ⟨u,i⟩).1)

def keptSpin (j : Fin m) : B.numberedRetainedCarrier edge x idx j ↪ B.AxisSpace x :=
  B.axisSpin x (idx.symm j).val

theorem keptSpin_slot (u : Ω × V) (i : retained x u) :
    (B.numberedRetainedRead edge x h hal idx u i).toEmbedding.trans (B.rowSpin edge x h u i.val) =
      B.keptSpin edge x idx (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1 := by
  apply Function.Embedding.ext
  intro a
  let t := B.numberedRetainedRead edge x h hal idx u i
  let d := (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1
  have name : (idx.symm (idx d)).val = (B.axisPin edge ⟨u,i.val⟩).1 :=
    (congrArg Subtype.val (idx.symm_apply_apply d)).trans
      ((congrArg Subtype.val (B.fibreKeptEnds_first edge x h hal u i)).trans
        (B.keptArg_index edge x h hal u i))
  apply Sigma.ext
  · exact name.symm
  · exact (B.axisRead_heq edge x h u i.val (t a)).trans
      (B.retainedRead_heq edge x h hal idx u i a)

end Holant.Pauli.Sites.Selection.Plan.Viewed
