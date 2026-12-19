import Holant.MachineWeylInverse

/-!
# Naming a network by the original Pauli lines

The input can contain padding labels. Every nonzero accepted matrix
must lie on one of the physical lines. Projective separation of the
Weyl table and equality of the two cardinalities force a bijection.
Both ends of an edge then have reciprocal scalars.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl

open Matrix Quadratic
variable {D J I G B k : Type} [Field k] [Fintype D]
  {M N : Matrix D D k} {c : k}

theorem dual_scalar [DecidableEq D] {A H : Matrix D D k}
    (inv : Mᵀ * N = 1) (dual : Aᵀ * H = 1)
    (nz : c ≠ 0) (eq : A = c • M) : H = c⁻¹ • N := by
  have e : Aᵀ * (c⁻¹ • N) = 1 := by
    rw [eq,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,inv,
      smul_smul,mul_inv_cancel₀ nz,one_smul]
  have w : H * Aᵀ = 1 := mul_eq_one_comm.mp dual
  calc
    H = H * (Aᵀ * (c⁻¹ • N)) := by rw [e,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,w,Matrix.one_mul]

def Refines (Q : I → Matrix (D × D) (D × D) k) (M : J → Matrix D D k) :=
  ∀ i T, Q i *ᵥ flat T = flat T → T ≠ 0 → ∃ j, ∃ c : k, T = c • M j

variable [Fintype G] [DecidableEq G] [AddCommGroup G] [AddCommGroup B]
  [DecidableEq D] [Nonempty D] {Q : I → Matrix (D × D) (D × D) k}
  {U : Matrix D G k} {V : Matrix G D k} {P : Characters G B k}

theorem Coordinates.nonzero (h : Coordinates Q U V P) (z : G × B) :
    op P U V z ≠ 0 := by
  intro hz
  have t := paired (P := P) h.forward h.inverse z
  rw [hz,Matrix.transpose_zero,Matrix.zero_mul] at t
  exact zero_ne_one t

theorem Coordinates.enumerate [Fintype B] [Fintype J] (h : Coordinates Q U V P)
    (hb : (Fintype.card B : k) ≠ 0) (up : Fintype.card B ≤ Fintype.card D)
    (size : Fintype.card J = Fintype.card D ^ 2)
    {A H : J → Matrix D D k} (inv : ∀ i, (A i)ᵀ * H i = 1) (hr : Refines Q A) :
    ∃ (σ : G × B ≃ J) (u : G × B → k), ∀ z,
      u z ≠ 0 ∧ op P U V z = u z • A (σ z) ∧
        partner P U V z = (u z)⁻¹ • H (σ z) := by
  have eq := h.both hb up
  have t (z : G × B) : ∃ j, ∃ c : k, op P U V z = c • A j := by
    obtain ⟨i,hi⟩ := h.line z.1 z.2
    exact hr i _ hi (h.nonzero z)
  choose σ u hu using t
  have nz (z) : u z ≠ 0 := fun hn =>
    h.nonzero z (by rw [hu z,hn,zero_smul])
  have inj : Function.Injective σ := by
    intro z w e
    apply distinct (P := P) (c := u z * (u w)⁻¹) h.inverse hb eq
    rw [hu z,hu w,e,smul_smul,mul_assoc,inv_mul_cancel₀ (nz w),mul_one]
  have bij := Fintype.bijective_iff_injective_and_card σ |>.mpr
    ⟨inj,by rw [Fintype.card_prod,← eq,h.card,size,pow_two]⟩
  exact ⟨Equiv.ofBijective σ bij,u,fun z =>
    ⟨nz z,hu z,dual_scalar (inv _) (paired h.forward h.inverse z) (nz z) (hu z)⟩⟩

end Holant.Oracle.Chart.Weyl
