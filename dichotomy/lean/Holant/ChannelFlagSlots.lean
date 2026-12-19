import Holant.ChannelFlagSandwich
import Holant.ChannelFlagSector

/-!
# Compressing a slot exchange to one sector

The two-copy exchange tests give product compressions. Reversing the
exchange transports this identity to a rectangularity test at a single
slot of the chosen sector.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

open Slot Change

omit [∀ i, Fintype (T i)] in
theorem swap_star (s : Finset I) : (flipGate (swap T s))ᴴ = flipGate (swap T s) := by
  ext x y
  simp only [Matrix.conjTranspose_apply,flipGate,Matrix.of_apply,apply_ite star,star_one,star_zero]
  apply if_congr _ rfl rfl
  rw [← Equiv.eq_symm_apply]
  exact eq_comm

theorem swap_square (s : Finset I) : flipGate (swap T s) * flipGate (swap T s) = 1 := by
  ext x y
  rw [flip_mul,flipGate,Matrix.of_apply,Matrix.one_apply]
  change (if (swap T s) ((swap T s).symm x) = y then (1 : ℂ) else 0) = _
  rw [Equiv.apply_symm_apply]

variable (L : Slot.Grid E)

omit [DecidableEq X] in
theorem gate_star (s : Finset L.I) : (L.gate s)ᴴ = L.gate s := by
  simp only [Grid.gate,Matrix.conjTranspose_sum,exchange,expand_star,swap_star]

omit [DecidableEq X] in
theorem gate_action (h : Sectors E) (j : J) (s : Finset L.I) :
    L.gate s * (L.V j ⊗ₖ L.V j) =
      (L.V j ⊗ₖ L.V j) * flipGate (swap (L.T j) s) := by
  let V := L.V j ⊗ₖ L.V j
  have hi : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      L.iso,Matrix.one_kronecker_one]
  have hr : L.gate s * (V * Vᴴ) = exchange (L.V j) s := by
    unfold V
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,L.supp,Grid.gate,
      Matrix.sum_mul,Finset.sum_eq_single_of_mem j (mem_univ _)]
    · exact (L.fixed j s).2
    · intro k _ hk
      rw [← L.supp,← exchange_empty]
      exact L.apart h hk _ _
  have hh := congrArg (fun M => M * V) hr
  change L.gate s * (V * Vᴴ) * V = V * flipGate (swap (L.T j) s) * Vᴴ * V at hh
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hi,Matrix.mul_one,Matrix.mul_assoc,hi,
    Matrix.mul_one] at hh
  exact hh

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

theorem reversed (H : Pauli.Physical S) (hd : D.PosDef) (hg : P.Allows S D)
    {W : Op (X × X)} (hw : (P.pair P).Allows S W) (hws : Wᴴ = W)
    {A : Matrix X Y ℂ} (hi : Aᴴ * A = 1)
    {F : Op (Y × Y)} (hf : F * F = 1) (hs : Fᴴ = F)
    (ha : W * (A ⊗ₖ A) = (A ⊗ₖ A) * F) :
    ∃ B C : Op Y, (Aᴴ * D * A) ⊗ₖ (1 : Op Y) = F * (B ⊗ₖ C) * F := by
  obtain ⟨B,C,h⟩ := sandwich H hd hg hw (A := A)
    ⟨(A ⊗ₖ A) * F,by rw [← Matrix.mul_assoc,ha,Matrix.mul_assoc,hf,Matrix.mul_one]⟩
  have ha' := congrArg Matrix.conjTranspose ha
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hws,hs] at ha'
  refine ⟨B,C,?_⟩
  rw [expand,hws,← Matrix.mul_assoc,← Matrix.mul_assoc,ha'] at h
  simp only [Matrix.mul_assoc] at h
  rw [ha] at h
  have hm : (A ⊗ₖ A)ᴴ * (D ⊗ₖ (1 : Op X)) * (A ⊗ₖ A) = (Aᴴ * D * A) ⊗ₖ (1 : Op Y) := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,hi]
  rw [← h,← hm]
  simp only [Matrix.mul_assoc]
  rw [hf,Matrix.mul_one,← Matrix.mul_assoc F F,hf,Matrix.one_mul]

theorem sector_test (H : Pauli.Physical S) (hd : D.PosDef) (hg : P.Allows S D)
    (h : Sectors E) (j : J) (s : Finset L.I) (hw : (P.pair P).Allows S (L.gate s)) :
    ∃ B C : Op (Config (L.T j)),
      ((L.V j)ᴴ * D * L.V j) ⊗ₖ (1 : Op (Config (L.T j))) =
        flipGate (swap (L.T j) s) * (B ⊗ₖ C) * flipGate (swap (L.T j) s) :=
  reversed H hd hg hw (gate_star L s) (L.iso j) (swap_square s) (swap_star s)
    (gate_action L h j s)

end Positive
end Holant.Channel.Filtration