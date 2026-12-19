import Holant.ClassicalSlotTerminal

/-!
# A physical realization of a compressed two-bundle state

Only the left chart is common to all labels in the same block.
The right chart, the two spectator multiplicities and the
normalizing scalar are allowed to depend on the local tuple.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center MatchedSpace

variable {X Y Z A B C : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [Nonempty B] {U : Matrix X (A × B) ℂ} {T : Op (A × C)} {R : Op (X × Y)}

structure Presentation (U : Matrix X (A × B) ℂ) (T : Op (A × C)) (R : Op (X × Y)) where
  D : Type
  [finite : Fintype D]
  [eq : DecidableEq D]
  [live : Nonempty D]
  V : Matrix Y (C × D) ℂ
  iso : Vᴴ * V = 1
  c : ℂ
  pos : 0 < c
  result : R = c • expand (U ⊗ₖ V) (padded B D T)

attribute [instance] Presentation.finite Presentation.eq Presentation.live

namespace Presentation

variable (g : Presentation U T R)

include g

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty B] in
theorem slices (ht : T.PosSemidef) :
    Center.slices R = (Center.slices T).map (action U) := by
  rw [g.result,scale_range _ g.pos.ne',padded_slices U g.iso ht]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty B] in
theorem positive (ht : T.PosSemidef) : R.PosSemidef := by
  rw [g.result]
  exact (expand_pos _ (padded_positive ht)).smul g.pos.le

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty B] in
theorem marginal :
    left R = (g.c * Fintype.card g.D) • action U (left T) := by
  refine (congrArg left g.result).trans ?_
  rw [left_smul,left_expand U g.iso,padded_left,expand_scalar,smul_smul,action_apply]

theorem matched (ht : T.PosSemidef) (hu : Uᴴ * U = 1)
    (hn : trace T = 1) (hr : Reader.Pass R) : Matched T := by
  have he : Reader.Pass (expand (U ⊗ₖ g.V) (padded B g.D T)) := by
    intro p n
    rw [g.result] at hr
    obtain ⟨c,hc,hm⟩ := hr (p.smul g.pos.le) (smul_ne_zero g.pos.ne' n)
    rw [smul_smul] at hm
    exact ⟨_,mul_ne_zero hc g.pos.ne',hm⟩
  have hl : T ≠ 0 := by intro hz; rw [hz,Matrix.trace_zero] at hn; exact zero_ne_one hn
  obtain ⟨c,_,M,hM⟩ := padded_pass ht (pass_restrict hu g.iso he) ht hl
  have hc := congrArg trace hM
  rw [M.rho_trace,Matrix.trace_smul,smul_eq_mul,hn,mul_one] at hc
  exact ⟨M,hM.trans (by rw [← hc,one_smul])⟩

theorem terminal {M : Blocks X Z} {j : Fin M.n} (k : Split U M j)
    (ht : T.PosSemidef) (hu : Uᴴ * U = 1) (hp : U * Uᴴ = block M j)
    (hn : trace T = 1) (hr : Reader.Pass R)
    (hs : Center.slices R = sector M j)
    (hd : Subsingleton (M.A j) ∨ Subsingleton (Fin k.n)) :
    Terminal T :=
  k.terminal hu hp (g.matched ht hu hn hr) ((g.slices ht).symm.trans hs) hd

end Presentation

end Slot

end Holant.Pauli

