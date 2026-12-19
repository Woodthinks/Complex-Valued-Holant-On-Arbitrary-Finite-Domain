import Holant.PassageDual
import Holant.SharedProjection

/-! Reading a projected observable through either orientation of a
local Kraus decomposition. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]
    {V : K → Matrix X Y ℂ} {W : L → Matrix Y Z ℂ}

namespace Passage
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]


omit [DecidableEq X] [Fintype X] in
theorem left_eq : left (choi V) = sigma V := left_choi _

theorem read_push (h : (sigma V).PosDef) {B : Op Y} {M : Op X}
    (he : M = push (choi V) B) (hc : Commute M (sigma V)) : phi V Bᵀ = M := by
  have hr : root (sigma V) * M = M * root (sigma V) := by
    rw [← powerAt_root h.posSemidef]
    exact powerAt_intertwine _ _ hc.symm.eq _
  have ha : applyK V Bᵀ = M * sigma V := by
    rw [← contraction_choi,he,← left_eq,push_left (by rwa [left_eq])]
  have hg : gamma (sigma V) M = applyK V Bᵀ := by
    rw [gamma,hr,Matrix.mul_assoc,root_sq h.posSemidef,ha]
  rw [phi_eq,← hg,invGamma_gamma h]

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem turned (x y : Y) (i j : X) :
    choi (dual (adj V)) (x,i) (y,j) = choi V (i,x) (j,y) := by
  simp [dual,adj,bar,choi]

theorem read_back (h : (sigma (adj V))ᵀ.PosDef) {B : Op X} {M : Op Y}
    (he : M = push (choi (dual (adj V))) B) (hc : Commute M (sigma (adj V))ᵀ) :
    phi (adj V) B = Mᵀ := by
  have ht := read_push (V := dual (adj V)) (by rwa [dual_sigma]) he (by rwa [dual_sigma])
  rw [dual_phi] at ht
  rw [← ht,Matrix.transpose_transpose]

variable {U : Matrix Z X ℂ} {F : Matrix L Y ℂ} [DecidableEq L]
theorem embedded (hu : Uᴴ * U = 1) (hf : Fᴴ * F = 1) (hv : Supported V)
    (hs : (sigma (embed U F V)).PosDef) (B : Op Y) :
    phi (embed U F V) (expand F B) = expand U (phi V B) := by
  have hc : Compression (embed U F V) V U F := ⟨hu,hf,hv,rfl⟩
  have h := hc.phi_eq (expand F B)
  rw [expand_pull hf,ambientPhi,normalizer,powerAt_inv_root hs] at h
  rw [phi_eq]
  exact h

end Passage
end Holant.Channel
