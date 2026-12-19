import Holant.MachineScanRetained
import Holant.ChannelFlagSpin
import Holant.ClassicalInside

/-! The physical spectral tests can be applied before selecting the
integral chart coordinates. The primal and dual matrices of the
arithmetic cut are expressed only in the selected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Chart.Observed
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open Transfer
open scoped Classical Kronecker

variable {X Y Z B I K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype B]
  [Fintype I] [Field K] [DecidableEq X] [DecidableEq Y] [DecidableEq B]
  {v : Place K} {M : Blocks X (B × Y)}
  {F : Matrix (X × (B × Y)) Z v.A} {G : Matrix Z (X × (B × Y)) v.A}
  {P : Matrix X X v.A} {c a : ℂ} {d n : ℕ} {L : Set ℂ}
  {E : I → Channel.Op B} {R : I → Channel.Op (X × Y)}

theorem retained_in_view (h : Spectra.Family n L E R)
    (tests : Spectra.Good (Good v) (Spectra.tests n L))
    (hc : c ≠ 0) (e : M.rho = c • Center.retain E R)
    (u : View ℂ X) (w : View ℂ (B × Y)) (hu : u.Isometry) (hw : w.Isometry)
    (purify : Controlled.conj (u.pair w).g (Center.retain E R) =
      F.map v.A.subtype * G.map v.A.subtype)
    (ha : a ≠ 0) (dual : G.map v.A.subtype = a • (F.map v.A.subtype)ᴴ)
    (hp : P.map v.A.subtype = Controlled.conj u.g (∑ i, MatchedSpace.block M i))
    (hd : Fintype.card X ≤ d) (sep : Multiplicity.Distinct K d) :
    ∃ T, Observed d (F.map v.reduce) (P.map v.reduce) T ∧
      Along v (Controlled.conj (u.pair u).g (Center.exchangeGate M)) T ∧
      Along v (Controlled.conj (u.pair u).g
        (Register.control (MatchedSpace.block M) (MatchedSpace.block M))) (T * T) := by
  obtain ⟨hs,hs'⟩ := h.cut tests hc e
  have leftIso : M.L.IsometricOn u.g.val := fun i j => by rw [hu.mul,Matrix.one_mul]
  have rightIso : M.R.bar.IsometricOn w.dual.g.val := fun i j => by rw [hw.dual.mul,Matrix.one_mul]
  let N := M.relocate u.g.val w.dual.g.val leftIso rightIso
  have rho : N.rho = Controlled.conj (u.pair w).g M.rho := by
    have he : (w.dual.g.valᴴ)ᵀ = w.g.val := by
      change (w.g.invᵀᴴ)ᵀ = w.g.val
      rw [hw]
      ext
      simp
    rw [(hu.pair hw).change]
    change (M.relocate u.g.val w.dual.g.val leftIso rightIso).rho =
      expand (u.g.val ⊗ₖ w.g.val) M.rho
    rw [Blocks.rho,Blocks.kraus_relocate,Blocks.rho,← he,expand_choi]
  have block (i : Fin M.n) : MatchedSpace.block N i = Controlled.conj u.g (MatchedSpace.block M i) := by
    rw [hu.change]
    exact MatchedSpace.block_relocated M leftIso rightIso i
  have exchange : Center.exchangeGate N = Controlled.conj (u.pair u).g (Center.exchangeGate M) := by
    rw [(hu.pair hu).change]
    exact Center.shift_exchange M leftIso rightIso
  have copy : Register.control (MatchedSpace.block N) (MatchedSpace.block N) =
      Controlled.conj (u.pair u).g (Register.control (MatchedSpace.block M) (MatchedSpace.block M)) := by
    simp only [Register.control,block,Controlled.conj,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (u.g.val * MatchedSpace.block M i * u.g.inv) ⊗ₖ
        (u.g.val * MatchedSpace.block M i * u.g.inv) =
      (u.g.val ⊗ₖ u.g.val) * (MatchedSpace.block M i ⊗ₖ MatchedSpace.block M i) *
        (u.g.inv ⊗ₖ u.g.inv)
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  have cut : Replay.cut (Good v) N := by
    refine ⟨?_,hs'.2⟩
    rw [rho]
    change Replay.regular (Good v) (trR (Controlled.conj (u.pair w).g M.rho))
    rw [← u.closeRight]
    exact regular_change u hs'.1
  have hr := (h.bounded e).2.2
  have reg : Replay.regular (Good v) (right N.rho) := by
    rw [rho,(hu.pair hw).change]
    change Replay.regular (Good v) (right (expand (u.g.val ⊗ₖ w.g.val) M.rho))
    rw [Inside.right_expand hu.mul,← hw.change]
    exact regular_change w (hr.regular fun z hz => tests z (Or.inr (Spectra.subset_grow _ _ hz)))
  let t : v.A := ⟨c,(v.A.valuation_le_one_iff _).mp hs.le⟩
  have ht : (t • G).map v.A.subtype = c • G.map v.A.subtype := by
    ext
    simp [t]
  have en : N.rho = F.map v.A.subtype * (t • G).map v.A.subtype := by
    rw [rho,e,ht,Matrix.mul_smul,← purify]
    simp only [Controlled.conj,Matrix.mul_smul,Matrix.smul_mul]
  have g : (t • G).map v.A.subtype = (c * a) • (F.map v.A.subtype)ᴴ := by
    rw [ht,dual,smul_smul]
  have hp' : P.map v.A.subtype = ∑ i, MatchedSpace.block N i := by
    rw [hp]
    simp only [block,Controlled.conj,Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
  rw [← Transport.total] at hp'
  obtain ⟨Q,q,k,l⟩ := exchange_pair en (mul_ne_zero hc ha) g hp' cut reg hd sep
  exact ⟨_,⟨Q,q,rfl⟩,exchange ▸ k,copy ▸ l⟩

end Holant.Oracle.Chart.Observed
