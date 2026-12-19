import Holant.ClassicalToralAdapt
import Holant.ClassicalSiteColumn

/-! Product frames on an entire physical incidence. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Profile
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

abbrev Frames (W : N.Profile p) := ∀ j i, Rot (W.L.T j i)
variable {W : N.Profile p} (F : W.Frames)

def gate (j : W.J) := kron fun i => (F j i).val

theorem gate_iso (j : W.J) : (gate F j)ᴴ * gate F j = 1 :=
  kron_iso _ fun i => rot_left (F j i)

theorem gate_full (j : W.J) : gate F j * (gate F j)ᴴ = 1 :=
  mul_eq_one_comm.mp (gate_iso F j)

def basis : Matrix D W.Index ℂ :=
  Matrix.of fun x a => (W.L.V a.1 * (gate F a.1)ᴴ) x a.2

theorem basis_proj : basis F * (basis F)ᴴ = N.active p := by
  rw [← W.panel.total]
  ext x y
  rw [Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((W.L.V j * (gate F j)ᴴ) * (W.L.V j * (gate F j)ᴴ)ᴴ) x y = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (gate F j)ᴴ,gate_iso,Matrix.one_mul,W.L.supp]

theorem basis_iso : (basis F)ᴴ * basis F = 1 := by
  ext ⟨j,x⟩ ⟨l,y⟩
  change ((W.L.V j * (gate F j)ᴴ)ᴴ * (W.L.V l * (gate F l)ᴴ)) x y = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (W.L.V j)ᴴ]
  by_cases e : j = l
  · subst l
    rw [W.L.iso,Matrix.one_mul,gate_full]
    simp [Matrix.one_apply]
  rw [W.orth e,Matrix.zero_mul,Matrix.mul_zero]
  simp [e]

def basisChange (r : N.Toral) := (N.rotated r.Q p)ᴴ * basis F

theorem active_rotated (r : N.Toral) (p : Σ v,I v) :
    N.rotated r.Q p * (N.rotated r.Q p)ᴴ = N.active p := by
  rw [rotated,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (r.Q p).val,
    rot_right,Matrix.one_mul]
  rfl

theorem change_iso (r : N.Toral) : (basisChange F r)ᴴ * basisChange F r = 1 := by
  rw [basisChange,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (N.rotated _ _),active_rotated,← basis_proj F,Matrix.mul_assoc,
    basis_iso,Matrix.mul_one,basis_iso]

theorem change_full (r : N.Toral) : basisChange F r * (basisChange F r)ᴴ = 1 := by
  rw [basisChange,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (basis F),basis_proj,← active_rotated r,Matrix.mul_assoc,
    N.rotated_iso,Matrix.mul_one,N.rotated_iso]

theorem change_apply (r : N.Toral) (x : N.Kept p) (j : W.J) (a : Config (W.L.T j)) :
    basisChange F r x ⟨j,a⟩ =
      Slot.Toral.view (N.rotated r.Q p) (W.L.V j) (fun i => (F j i)⁻¹) x a := by
  change ((N.rotated r.Q p)ᴴ * (W.L.V j * (gate F j)ᴴ)) x a = _
  rw [gate,kron_star]
  rfl

end Holant.Pauli.Sites.Profile
