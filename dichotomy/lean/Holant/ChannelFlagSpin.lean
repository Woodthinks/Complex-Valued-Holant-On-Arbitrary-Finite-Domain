import Holant.ChannelFlagScanDisplay

/-!
# Covariance of a replay test under unitary frames

The transported matched decomposition has the same weights and
spectator masses. This permits one spectral list for every orientation
of a local basis, including the contravariant copies of that basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp

open Matrix Finset Controlled Pauli Pauli.Center Pauli.MatchedSpace
open scoped Classical Kronecker ComplexOrder MatrixOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {G : View ℂ X} {H : View ℂ Y}

def View.Isometry (G : View ℂ X) : Prop := G.g.inv = G.g.valᴴ

namespace View.Isometry

theorem pair (g : G.Isometry) (h : H.Isometry) : (G.pair H).Isometry := by
  change G.g.inv ⊗ₖ H.g.inv = (G.g.val ⊗ₖ H.g.val)ᴴ
  rw [g,h,Matrix.conjTranspose_kronecker]

theorem dual (g : G.Isometry) : G.dual.Isometry := by
  change G.g.valᵀ = G.g.invᵀᴴ
  rw [g]
  ext
  simp

theorem mul (g : G.Isometry) : G.g.valᴴ * G.g.val = 1 := by
  rw [← g,G.g.inv_val]

theorem change (g : G.Isometry) (A : Channel.Op X) :
    conj G.g A = expand G.g.val A := by rw [conj,g,expand]

theorem psd (g : G.Isometry) {A : Channel.Op X} (ha : A.PosSemidef) :
    (conj G.g A).PosSemidef := by
  rw [g.change,expand]
  exact ha.mul_mul_conjTranspose_same G.g.val

theorem supp (g : G.Isometry) {A B : Channel.Op X} (h : SupportOf A B) :
    SupportOf (conj G.g A) (conj G.g B) := by
  constructor
  · rw [g.change,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,h.hermitian,Matrix.mul_assoc]
  · rw [← Controlled.conj_mul,h.fixed]
  intro T ht
  have ha : A * (G.g.inv * T) = 0 := by
    have he := congrArg (G.g.inv * ·) ht
    simpa only [conj,← Matrix.mul_assoc,G.g.inv_val,Matrix.one_mul,Matrix.mul_zero] using he
  rw [conj,Matrix.mul_assoc,Matrix.mul_assoc,h.kernel _ ha,Matrix.mul_zero]

end View.Isometry

theorem regular_change {Good : ℂ → Prop} {A : Channel.Op X} (G : View ℂ X)
    (e : Replay.regular Good A) : Replay.regular Good (conj G.g A) := by
  have h : spectrum ℂ (conj G.g A) = spectrum ℂ A := spectrum.units_conjugate (u := G.g)
  intro z hz
  exact e z (h ▸ hz)

theorem shift_cut {Good : ℂ → Prop} (g : G.Isometry) (h : H.Isometry)
    (M : Blocks X Y) (c : Replay.cut Good M) :
    ∃ N : Blocks X Y, Replay.cut Good N ∧ N.rho = conj (G.pair H).g M.rho ∧
      (∀ i, ∃ j, block N j = conj G.g (block M i)) ∧
      exchangeGate N = conj (G.pair G).g (exchangeGate M) := by
  have hs : M.L.IsometricOn G.g.val := fun j k => by rw [g.mul,Matrix.one_mul]
  have hg : M.R.bar.IsometricOn H.dual.g.val := fun j k => by rw [h.dual.mul,Matrix.one_mul]
  let N := M.relocate G.g.val H.dual.g.val hs hg
  have e : N.rho = conj (G.pair H).g M.rho := by
    have he : (H.dual.g.valᴴ)ᵀ = H.g.val := by
      change (H.g.invᵀᴴ)ᵀ = H.g.val
      rw [h]
      ext
      simp
    rw [(g.pair h).change]
    change (M.relocate G.g.val H.dual.g.val hs hg).rho =
      expand (G.g.val ⊗ₖ H.g.val) M.rho
    rw [Blocks.rho,Blocks.kraus_relocate,Blocks.rho,← he,expand_choi]
  refine ⟨N,⟨?_,c.2⟩,e,fun i => ⟨i,?_⟩,?_⟩
  · rw [e]
    change Replay.regular Good (trR (conj (G.pair H).g M.rho))
    rw [← G.closeRight]
    exact regular_change G c.1
  · rw [g.change]
    exact block_relocated M hs hg i
  rw [(g.pair g).change]
  exact shift_exchange M hs hg

end Holant.Channel.Filtration.ReplayOp
