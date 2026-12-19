import Holant.MachineScanObserved

/-! The exclusion set already used to replay controlled sectors also
ensures the right inverse needed by the executable test. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Oracle.Chart.Observed
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open Transfer
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z B I K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype B]
    [Fintype I] [Field K] [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    {v : Place K} {M : Blocks X (B × Y)}
    {F : Matrix (X × (B × Y)) Z v.A} {G : Matrix Z (X × (B × Y)) v.A}
    {P : Matrix X X v.A} {c a : ℂ} {d n : ℕ} {L : Set ℂ}
    {E : I → Channel.Op B} {R : I → Channel.Op (X × Y)}

theorem retained (h : Spectra.Family n L E R)
    (tests : Spectra.Good (Good v) (Spectra.tests n L))
    (hc : c ≠ 0) (e : M.rho = c • Center.retain E R)
    (purify : Center.retain E R = F.map v.A.subtype * G.map v.A.subtype)
    (ha : a ≠ 0) (dual : G.map v.A.subtype = a • (F.map v.A.subtype)ᴴ)
    (hp : P.map v.A.subtype = ∑ i, MatchedSpace.block M i)
    (hd : Fintype.card X ≤ d) (sep : Multiplicity.Distinct K d) :
    ∃ W, Observed d (F.map v.reduce) (P.map v.reduce) W ∧
      Along v (Center.exchangeGate M) W ∧
      Along v (Register.control (MatchedSpace.block M) (MatchedSpace.block M)) (W * W) := by
  obtain ⟨hs,hs'⟩ := h.cut tests hc e
  have hr := (h.bounded e).2.2
  have reg : Replay.regular (Good v) (right M.rho) :=
    hr.regular fun z hz => tests z (Or.inr (Spectra.subset_grow _ _ hz))
  let t : v.A := ⟨c,(v.A.valuation_le_one_iff _).mp hs.le⟩
  have ht : (t • G).map v.A.subtype = c • G.map v.A.subtype := by
    ext; simp [t]
  have e' : M.rho = F.map v.A.subtype * (t • G).map v.A.subtype := by
    rw [ht,Matrix.mul_smul,← purify,e]
  have g : (t • G).map v.A.subtype = (c * a) • (F.map v.A.subtype)ᴴ := by
    rw [ht,dual,smul_smul]
  rw [← Transport.total] at hp
  obtain ⟨Q,q,w,u⟩ := exchange_pair e' (mul_ne_zero hc ha) g hp hs' reg hd sep
  exact ⟨_,⟨Q,q,rfl⟩,w,u⟩

end Holant.Oracle.Chart.Observed
