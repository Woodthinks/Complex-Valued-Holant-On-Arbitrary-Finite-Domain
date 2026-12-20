import Holant.ScalarCoverNativeData
import Holant.ScalarCoverSectorLabels
import Holant.ResidueTerminalNativeTile
import Holant.ResidueTerminalMaskBook
import Holant.ResidueToralLift

/-! The booked local mask reads the retained coefficients and the same
weighted pure matrices as the sector presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Channel.Filtration Descent Pauli
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype V] [DecidableEq V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {pin : (Σ v,I v) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L E y)

/-- The normal output differs from the native ket by one nonzero
factor per site, independent of the chosen word. -/
theorem output_native_units :
    ∃ a : V → kˣ, ∀ v z, y v z = (a v : k) * Descent.reduce n.place n.actualPrimal v z := by
  let _ : CharP k n.p := n.characteristic
  obtain ⟨a,t,ha,ans,read⟩ := n.fitted.entry_toral_lift n.prime n.rational n.conditions.admissible
  refine ⟨fun v => Units.mk0 _ (ha v),?_⟩
  intro v z
  have lifted : t v z = a v * n.actualPrimal v z := by
    apply n.place.A.subtype_injective
    rw [map_mul]
    change complexify n.place t v z = (a v : ℂ) * complexify n.place n.actualPrimal v z
    rw [n.actualPrimal_complex]
    exact read v z
  exact (congrFun (congrFun (ans.trans n.output.symm) v) z).symm.trans
    ((congrArg n.place.reduce lifted).trans (map_mul n.place.reduce _ _))

end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix

theorem sectorDiagonalAt.preserves {ι κ k : Type} [Field k] {ν : Descent.Place k}
    {M : Matrix ι κ k} {N : Matrix ι κ ν.A} (h : sectorDiagonalAt ν M N)
    (i : ι) (j : κ) (live : ν.reduce (N i j) ≠ 0) : M i j ≠ 0 := by
  obtain ⟨left,right,eq⟩ := h
  exact (eq i j).trans_ne (mul_ne_zero (mul_ne_zero (right j).ne_zero live) (left i).ne_zero)

end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}



variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

namespace NativeSector
open Channel.Filtration.Physical Channel.Filtration.ReplayOp
variable {book} {edge : Fin G.edges → Equiv.Perm Unit} {q : ∀ e, (n.scan.Selection).J (headAt (Many.ends G) e)} (s : book.NativeSector edge q)
  {Γ : (n.placement.viewed).KeptWire edge s.occupation → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : (n.placement.viewed).KeptWire edge s.occupation, Γ e → Relay.Label ((n.placement.viewed).axisCarrier s.occupation e.val) k)

include s in
theorem mask_live (v : Fin G.vertices) :
    compressActive (Many.ends G)
      (maskInclusion (K:=k) (fun c => n.placement.plan.mask c (q c)))
      (maskRestriction (K:=k) (fun c => n.placement.plan.mask c (q c)))
      (Descent.reduce n.place n.actualPrimal) v ≠ 0 :=
  book.occupied_mask_compressed_nonzero v (s.occupation () v) q (s.port_label v)

def maskDigits (v : Fin G.vertices) (z : Config ((W).Row v (s.occupation () v).val)) :
    ∀ i : ports G v, {d : D // let e := Channel.Filtration.Physical.edge (Many.ends G) v i
      n.placement.plan.mask e (q e) d} :=
  fun i => ⟨(B).word v (s.occupation () v).val z i,by
    dsimp only
    rw [← s.port_label v i]
    exact (B).word_in_mask v (s.occupation () v).val z i⟩


end NativeSector

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
