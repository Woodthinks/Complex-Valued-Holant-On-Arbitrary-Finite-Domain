import Holant.ClassicalRegister
import Holant.ClassicalRankPattern

/-!
# Ranks of a matched cut

The shared factor is counted by both marginals. Each pair of spectator
indices contributes a single nonzero Kraus column. These columns are
independent even when the shared factor is an arbitrary entangled line.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace MatchedSpace

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] (M : Blocks X Y)

theorem state_rank : M.rho.rank = Fintype.card M.BC := by
  let A := Matrix.of fun (p : X × Y) s => M.kraus s p.1 p.2
  have he : M.rho = A * Aᴴ := by
    ext p q
    simp only [Blocks.rho,choi,A,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have hi : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h (x : X) (y : Y) : (∑ s, M.kraus s x y * z s) =
        (0 : X → ℂ) x * (0 : Y → ℂ) y := by
      rw [Pi.zero_apply,zero_mul]
      exact congrFun hz (x,y)
    funext ⟨i,b,c⟩
    obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
    have hx := read_pair M h i a a b c
    simp only [coeffL,dotProduct_zero,zero_mul,↓reduceIte] at hx
    exact (mul_eq_zero.mp hx.symm).resolve_left (scale_ne M i a b c)
  rw [he,Matrix.rank_self_mul_conjTranspose,Matrix.rank,
    LinearMap.finrank_range_of_inj hi,Module.finrank_eq_card_basis (Pi.basisFun ℂ M.BC)]

theorem frame_rank [DecidableEq I] (F : Frame X I) (w : I → ℂ) (hw : ∀ i, w i ≠ 0) :
    (F.diagonal w).rank = Fintype.card I := by
  let W := Matrix.of fun x i => F.vec i x
  have hW : Wᴴ * W = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact F.orth i j
  have hd : F.diagonal w = W * Matrix.diagonal w * Wᴴ := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Frame.diagonal,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Frame.unit_apply,
      Matrix.mul_diagonal,Matrix.conjTranspose_apply,W,Matrix.of_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hk : Wᴴ * F.diagonal w * W = Matrix.diagonal w := by
    rw [hd,← Matrix.mul_assoc,← Matrix.mul_assoc,hW,Matrix.one_mul,
      Matrix.mul_assoc,hW,Matrix.mul_one]
  have hr : (Matrix.diagonal w).rank = Fintype.card I := by
    apply Matrix.rank_of_det_ne_zero
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)
  refine le_antisymm ?_ ?_
  · rw [hd,← hr]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← hr,← hk]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem mass_ne (p : Amplitudes I) (i : I) : p.mass i ≠ 0 :=
  pow_ne_zero _ (p.coeff_ne_zero i)

theorem left_rank : (left M.rho).rank = Fintype.card M.AB := by
  rw [M.left_rho]
  exact frame_rank M.L _ (fun t => mul_ne_zero
    (mul_ne_zero (mass_ne M.p t.1) (mass_ne (M.eta t.1) t.2.1)) (mass_ne (M.beta t.1) t.2.2))

theorem right_rank : (right M.rho).rank = Fintype.card M.AC := by
  rw [M.right_rho]
  exact frame_rank M.R _ (fun t => mul_ne_zero
    (mul_ne_zero (mass_ne M.p t.1) (mass_ne (M.eta t.1) t.2.1)) (mass_ne (M.theta t.1) t.2.2))

theorem single_sum {A : Type} [AddCommMonoid A] (h : Subsingleton I) (i : I) (f : I → A) :
    ∑ j, f j = f i :=
  Fintype.sum_eq_single i (fun j hj => (hj (h.elim j i)).elim)

theorem single_mass (p : Amplitudes I) (h : Subsingleton I) (i : I) :
    p.mass i = 1 := (single_sum h i _).symm.trans p.total

theorem sizes (hn : Subsingleton (Fin M.n)) (i : Fin M.n) :
    M.rho.rank = M.b i * M.c i ∧
    (left M.rho).rank = M.a i * M.b i ∧
    (right M.rho).rank = M.a i * M.c i := by
  simp only [state_rank,left_rank,right_rank,Blocks.AB,Blocks.AC,Blocks.BC,
    Fintype.card_sigma,Fintype.card_prod,Blocks.A,Blocks.B,Blocks.C,Fintype.card_fin,
    single_sum hn i,and_self]

theorem product_rank (hn : Subsingleton (Fin M.n)) {i : Fin M.n} (ha : Subsingleton (M.A i)) :
    M.rho.rank = (left M.rho).rank * (right M.rho).rank := by
  obtain ⟨he,hl,hr⟩ := sizes M hn i
  have : Nonempty (M.A i) := amplitude_nonempty (M.eta i)
  have ea : M.a i = 1 := (Fintype.card_fin _).symm.trans (Fintype.card_eq_one_iff.mpr
    ⟨Classical.choice this, fun _ => ha.elim _ _⟩)
  rw [he,hl,hr,ea,one_mul,one_mul]

theorem full_rank (hn : Subsingleton (Fin M.n)) {i : Fin M.n} (hb : Subsingleton (M.B i)) :
    (right M.rho).rank = (left M.rho).rank * M.rho.rank := by
  obtain ⟨he,hl,hr⟩ := sizes M hn i
  obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
  have eb : M.b i = 1 := (Fintype.card_fin _).symm.trans (Fintype.card_eq_one_iff.mpr
    ⟨b, fun _ => hb.elim _ _⟩)
  rw [he,hl,hr,eb,mul_one,one_mul]

theorem product (hn : Subsingleton (Fin M.n)) {i : Fin M.n} (ha : Subsingleton (M.A i)) :
    M.rho = left M.rho ⊗ₖ right M.rho := by
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  have ep := single_mass M.p hn i
  have ec := single_mass (M.eta i) ha a
  rw [M.left_rho,M.right_rho,M.expansion]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [Frame.diagonal,Fintype.sum_sigma,Fintype.sum_prod_type,single_sum hn i,
    single_sum ha a,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul_sum,Blocks.pair,Blocks.wt,Blocks.leftWeight,
    Blocks.rightWeight,ep,ec,one_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  unfold Amplitudes.mass at ec
  rw [mul_assoc _ ((M.eta i).coeff a) ((M.eta i).coeff a),← sq,ec,mul_one]
  ring


end MatchedSpace

end Holant.Pauli

