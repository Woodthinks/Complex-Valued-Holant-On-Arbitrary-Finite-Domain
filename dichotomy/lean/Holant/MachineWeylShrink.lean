import Holant.MachineWeylProducts
import Holant.MachineWeylSpecialization

/-!
# An integral chart for every integral line packet

A single scalar rescales the two inverse matrices in opposite
directions. No extension of the valuation ring is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Finset Quadratic

variable {D G B I : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup B]
  (O : ValuationSubring ℂ)
  {U : Matrix D G ℂ} {V : Matrix G D ℂ}
  {Q : I → Matrix (D × D) (D × D) ℂ}
  {P : Characters G B ℂ}

omit [Nonempty D] in
theorem Coordinates.scale (hc : Coordinates Q U V P) {a : ℂ} (ha : a ≠ 0) :
    Coordinates Q (a⁻¹ • U) (a • V) P := by
  refine ⟨?_,?_,fun x b => ?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ha,one_smul,hc.forward]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ ha,one_smul,hc.inverse]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ ha,one_smul]
  exact hc.line x b

variable [Fintype B]

theorem Coordinates.shrink (hc : Coordinates Q U V P)
    (hq : ∀ l i j, Q l i j ∈ O)
    (hr : ∀ l, ∃ M N, Pair (Q l) M N (Fintype.card D : ℂ)⁻¹)
    (hb : (Fintype.card B : ℂ)⁻¹ ∈ O) :
    ∃ (F : Matrix D G O) (H : Matrix G D O), Coordinates Q (F.map O.subtype) (H.map O.subtype) P := by
  obtain ⟨i,j,h⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! hz
    have t := hc.forward
    rw [show U = 0 from Matrix.ext hz,Matrix.zero_mul] at t
    exact zero_ne_one t
  obtain ⟨⟨x,y⟩,_,r⟩ := exists_max_image univ (fun p : D × G => O.valuation (U p.1 p.2))
    ⟨(i,j),mem_univ _⟩
  have pos : 0 < O.valuation (U x y) := (pos_of_ne_zero ((map_ne_zero _).mpr h)).trans_le
    (r (i,j) (mem_univ _))
  have hn : U x y ≠ 0 := (map_ne_zero _).mp pos.ne'
  have hi (s t) : (U x y)⁻¹ * U s t ∈ O := by
    rw [← O.valuation_le_one_iff,map_mul,map_inv₀]
    exact (mul_le_mul_of_nonneg_left (r (s,t) (mem_univ _)) zero_le).trans_eq (inv_mul_cancel₀ pos.ne')
  exact ⟨Matrix.of fun s t => ⟨_,hi s t⟩,Matrix.of fun s t => ⟨_,hc.integral O hq hr hb x t y s⟩,
    hc.scale hn⟩

variable [Fintype I] {k : Type} [Field k]

theorem Coordinates.residue (ρ : O →+* k) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    (Q' : I → Matrix (D × D) (D × D) O)
    (hc : Coordinates (fun i => (Q' i).map O.subtype) U V P)
    (hr : ∀ l, ∃ M N, Pair ((Q' l).map O.subtype) M N (Fintype.card D : ℂ)⁻¹)
    (hb : (Fintype.card B : k) ≠ 0) : HasChart G B (fun i => (Q' i).map ρ) := by
  have hi : (Fintype.card B : ℂ)⁻¹ ∈ O := by
    obtain ⟨z,hz⟩ := unit (Fintype.card B : O) (by rwa [map_natCast])
    have he := congrArg O.subtype z.val_inv
    rw [map_mul,map_one,hz,map_natCast] at he
    rw [← eq_inv_of_mul_eq_one_right he]
    exact z.inv.property
  obtain ⟨F,H,hF⟩ := hc.shrink O (fun l i j => (Q' l i j).property) hr hi
  exact specialize O.subtype Subtype.val_injective ρ hb Q' F H
    (fun b g => ⟨_,integral_phase O P b g⟩) P (fun _ _ => rfl) hF

end Holant.Oracle.Chart.Weyl
