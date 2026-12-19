import Holant.PassageModes

/-! Projection between toral observables preserves the constant
direction and its orthogonal complement. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset

open Mixing
abbrev op (p : Σ v,I v) :=
  (readDiagonal (r.Q p)).comp (r.coord pin p)

variable {pin} (h : Aligned N.sides pin)
include h in
theorem op_inj (p : Σ v,I v) : Function.Injective (r.op pin p) :=
  (read_inj _).comp (r.coord_inj h p)

variable {v : V} {i j : I v}
def atOp (v : V) (i : I v) (M : Op (N.Kept ⟨v,i⟩)) :=
  slot (Change.Bundle.one (fun k => N.Kept ⟨v,k⟩) i) M (N.rescaled r.c v)

theorem at_dot (i : I v) (x y : N.Kept ⟨v,i⟩ → ℝ) :
    star (r.atOp v i (realRotate (r.Q ⟨v,i⟩) x)) ⬝ᵥ
      r.atOp v i (realRotate (r.Q ⟨v,i⟩) y) =
      ((∑ k, r.freq ⟨v,i⟩ k * (x k * y k) : ℝ) : ℂ) := by
  rw [atOp,atOp,dot_mass (System.localQ r.Q v)]
  have e := marginal_diagonal (System.localQ r.Q v) (N.rescaled r.c v) i _
    (r.frames.freq ⟨v,i⟩)
  have eq := Weight.push (fun z : Config (fun t => N.Kept ⟨v,t⟩) => z i)
    (mass (System.localQ r.Q v) (N.rescaled r.c v)) (fun k => x k * y k)
  rw [funext e] at eq
  rw [← show ∑ z, mass (System.localQ r.Q v) (N.rescaled r.c v) z * (x (z i) * y (z i)) =
    ∑ k, r.freq ⟨v,i⟩ k * (x k * y k) from eq]
  apply congrArg Complex.ofReal
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_dot (i : I v) (z : N.Kept ⟨v,i⟩ → ℝ) :
    star (N.rescaled r.c v) ⬝ᵥ r.atOp v i (realRotate (r.Q ⟨v,i⟩) z) =
      ((∑ k, r.freq ⟨v,i⟩ k * z k : ℝ) : ℂ) := by
  have he := r.at_dot i 1 z
  rw [read_one,atOp,slot_one] at he
  simpa only [Pi.one_apply,one_mul] using he

include h
theorem op_in (i : I v) (x : r.mode pin (pin ⟨v,i⟩).1) :
    r.op pin ⟨v,i⟩ x ∈ (System.localChoice r.T v).torus i :=
  ((r.frames.1 v i).iff _).mpr (r.coord_mem h _ x)

theorem projection_image (hij : i ≠ j) (x : r.mode pin (pin ⟨v,j⟩).1) :
    ∃ y, r.op pin ⟨v,i⟩ y =
      project (N.rescaled r.c v) i j hij (r.op pin ⟨v,j⟩ x) := by
  let F := System.localChoice r.T v
  have hm := r.op_in h j x
  let u := (⟨_,F.within j hm⟩ : Space _ _ j)
  have ht := (F.member i (F.site.pushTo i j u)).mpr
    (F.push i j u ((F.member j u).mp hm))
  rw [F.site.push_eq hij] at ht
  obtain ⟨a,ha,he⟩ := (r.frames.1 v i).expand ht
  have hz : ∑ t, r.freq ⟨v,i⟩ t * a t = 0 := by
    apply Complex.ofReal_injective
    rw [← r.mean_dot,Complex.ofReal_zero]
    have ep := project_dot _ hij (F.site.full i) 1 (r.op pin ⟨v,j⟩ x)
    rw [slot_one,← show realRotate (r.Q ⟨v,i⟩) a =
      project (N.rescaled r.c v) i j hij (r.op pin ⟨v,j⟩ x) from he] at ep
    exact ep.symm.trans ((r.mean_dot j _).trans (by rw [r.coord_mean h,Complex.ofReal_zero]))
  obtain ⟨y,hy⟩ := r.coord_onto h ⟨v,i⟩ _ ha hz
  exact ⟨y,(congrArg (realRotate (r.Q ⟨v,i⟩)) hy).trans he⟩

end Toral
end Holant.Pauli.Sites
