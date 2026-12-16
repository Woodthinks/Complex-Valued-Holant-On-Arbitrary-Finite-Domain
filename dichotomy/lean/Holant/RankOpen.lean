import Holant.RankBasic
import Holant.FiniteProducts

/-! A homogeneous principal open condition for rank interpolation.
It imposes unit rank on the prescribed corner together with one
nonvanishing entry on the varying middle matrix. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

def probe (P A : Mat D) (p : D × D) (N : Mat D) :=
  (corner P (A*N*A)).det * N p.1 p.2

def good (P A : Mat D) (p : D × D) (S : Set (Mat D)) :=
  {N ∈ S | Through P (A*N*A) ∧ N p.1 p.2 ≠ 0}

variable {P A G N : Mat D} {S : Set (Mat D)} {p : D × D}

theorem regular_probe (P A : Mat D) (p : D × D) :
    Regular (fun v => probe P A p (mat v)) := by
  refine Regular.mul (Regular.det ?_) (Regular.var _)
  intro i j
  simp only [corner,Matrix.add_apply,Matrix.mul_apply,mat,Matrix.of_apply]
  apply Regular.add _ (Regular.const _)
  apply Regular.sum
  intro t
  apply Regular.mul _ (Regular.const _)
  apply Regular.sum
  intro a
  apply Regular.mul (Regular.const _)
  apply Regular.sum
  intro b
  apply Regular.mul _ (Regular.const _)
  apply Regular.sum
  intro c
  exact (Regular.const _).mul (Regular.var _)

theorem good_iff : N ∈ good P A p S ↔ N ∈ S ∧ probe P A p N ≠ 0 := by
  simp only [good,Set.mem_ofPred_eq,probe,Through,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,mul_ne_zero_iff]

theorem probe_smul (hp : P * P = P) (A : Mat D) (p : D × D)
    (v : D × D → ℂ) (a : ℂ) (h : probe P A p (mat v) = 0) :
    probe P A p (mat (a • v)) = 0 := by
  change probe P A p (a • mat v) = 0
  rw [probe,Matrix.mul_smul,Matrix.smul_mul,corner_smul hp,det_mul,Matrix.smul_apply,smul_eq_mul]
  rw [probe] at h
  rcases mul_eq_zero.mp h with e|e <;> simp only [e,mul_zero,zero_mul]

theorem good_dense (hp : P * P = P) (ha : Through P A) (he : P p.1 p.2 ≠ 0)
    (hc : tab P ∈ cone (tab '' S)) : tab P ∈ cone (tab '' good P A p S) := by
  have nz : probe P A p (mat (tab P)) ≠ 0 :=
    mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp (through_square hp ha)).ne_zero he
  apply cone_mono _ (cone_restrict (regular_probe P A p) hc (probe_smul hp A p) nz)
  rintro _ ⟨⟨x,hx,rfl⟩,h⟩
  exact subset_cone _ ⟨x,good_iff.mpr ⟨hx,h⟩,rfl⟩

theorem good_exists (hp : P * P = P) (ha : Through P A) (he : P p.1 p.2 ≠ 0)
    (hc : tab P ∈ cone (tab '' S)) : (good P A p S).Nonempty := by
  obtain ⟨_,⟨a,_,⟨N,hN,rfl⟩,rfl⟩,hn⟩ :=
    hull_witness (Regular.var p) (good_dense hp ha he hc) he
  exact ⟨N,hN⟩

theorem lift_regular (A G : Mat D) (p s : D × D) :
    Regular (fun v => tab (lift A G p (mat v)) s) := by
  simp only [lift,tab,Matrix.add_apply,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,mat,Matrix.of_apply]
  apply Regular.add _ ((Regular.var _).mul (Regular.const _))
  apply Regular.sum
  intro i
  exact (Regular.const _).mul ((Regular.var _).sub ((Regular.var p).mul (Regular.const _)))

theorem lift_cone (A G : Mat D) (p : D × D)
    (hc : tab P ∈ cone (tab '' S)) :
    tab (lift A G p P) ∈ cone (tab '' (lift A G p '' S)) := by
  apply cone_substitution (f := fun v => tab (lift A G p (mat v))) (lift_regular A G p) _ _ hc
  · intro v _ a
    refine ⟨a,?_⟩
    change tab (lift A G p (a • mat v)) = tab (a • lift A G p (mat v))
    rw [lift,lift,Matrix.smul_apply,smul_eq_mul,mul_smul,mul_smul,← smul_sub,
      Matrix.mul_smul,smul_add]
  · rintro _ ⟨x,hx,rfl⟩
    exact subset_cone _ ⟨_,⟨x,hx,rfl⟩,rfl⟩

end Holant.Rank
