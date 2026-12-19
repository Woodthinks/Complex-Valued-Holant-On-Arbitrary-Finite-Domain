import Holant.MachineFuseControl
import Holant.ClassicalHistoryIncidence

/-!
# Equality of physical matrix lines at a history

A scalar common to a family of line operators can be removed once
for the whole equality. Fusion then realizes matrix multiplication
of two independently indexed families in the same ambient space.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Triangle
open scoped Kronecker

variable {C D X I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  [Fintype I] [Fintype J]

def Copies (h : History S) (P : Placement C D X) (M : I → Op X) :=
  h.Has ((matrices P).pair (matrices P)) (Register.control (outer ∘ M) (outer ∘ M))

theorem scalar_control (c : ℂ) (U : I → Op X) :
    Register.control (fun i => c • U i) (fun i => c • U i) =
      (c*c) • Register.control U U := by
  simp only [Register.control,Matrix.smul_kronecker,Matrix.kronecker_smul,
    smul_smul,Finset.smul_sum]

namespace Copies
variable {M : I → Op X} {N : J → Op X}

theorem from_scalar {c : ℂ} (hc : c ≠ 0)
    (e : h.Has ((matrices P).pair (matrices P))
      (Register.control (fun i => c • outer (M i)) (fun i => c • outer (M i)))) :
    h.Copies P M := by
  rw [scalar_control] at e
  have a := e.smul (c*c)⁻¹
  rw [inv_smul_smul₀ (mul_ne_zero hc hc)] at a
  exact a

theorem scale (e : h.Copies P M) (c : ℂ) :
    h.Has ((matrices P).pair (matrices P))
      (Register.control (fun i => c • outer (M i)) (fun i => c • outer (M i))) := by
  rw [scalar_control]
  exact Has.smul e _

variable [Fintype X] [DecidableEq X] [DecidableEq D] [Nonempty D]

theorem combine (H : Physical S) (e : h.Copies P M) (f : h.Copies P N) :
    h.Copies P (fun z : I × J => M z.1 * N z.2) := by
  let Γ := h.returns H P
  let t := (operator X).pair (operator X)
  have hw : wire X ∈ Γ.gates (operator X) := h.constant H (H.wire P)
  have hm : Register.control (outer ∘ M) (outer ∘ M) ∈ Γ.gates t := e
  have hn : Register.control (outer ∘ N) (outer ∘ N) ∈ Γ.gates t := f
  have ht := Link.combine hw hm hn
  simp only [Function.comp_def,together,Link.fuse_product] at ht
  exact ht

end Copies
end Holant.Pauli.History
