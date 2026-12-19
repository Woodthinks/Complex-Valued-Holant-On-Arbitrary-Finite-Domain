import Holant.MachineWeylReflect
import Holant.MachinePureColumns

/-!
# Descent of the dual without observing it

In a complete projector decomposition, expectations on projected
matrix units determine the dual. A nonzero expectation is an
eigenvalue obtained by dividing two entries in the base field.
Thus a normalized dual over an extension automatically belongs to
the field of the projectors and the primal vector.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

variable {K Ω X : Type} [Field K] [Field Ω] [Fintype X] (u : K →+* Ω)
    {f : X → K} {g : X → Ω}

theorem expectation (x : X) (hx : f x ≠ 0) (M : Matrix X X K)
    (h : Follows (u ∘ f) g (M.map u)) :
    ∃ v : K, u v = g ⬝ᵥ (M.map u *ᵥ (u ∘ f)) := by
  by_cases hz : g ⬝ᵥ (M.map u *ᵥ (u ∘ f)) = 0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  refine ⟨(M *ᵥ f) x / f x,?_⟩
  rw [map_div₀,div_eq_iff ((map_ne_zero u).mpr hx)]
  exact (congrFun (Follows.act u M f) x).trans (congrFun (h hz) x)

variable {I : Type} [Fintype I] [DecidableEq I] {D J : I → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (J i)]
    {Q : ∀ i, J i → Matrix (D i × D i) (D i × D i) K}

def piece (Q : ∀ i, J i → Matrix (D i × D i) (D i × D i) K)
    (x y : ∀ i, D i) (j : ∀ i, J i) :=
  kron fun i => sample (Q i (j i)) (y i,x i)

omit [∀ i, Fintype (D i)] in
theorem unit_sum (total : ∀ i, ∑ j, Q i j = 1) (x y : ∀ i, D i) :
    ∑ j, piece Q x y j = Matrix.single y x 1 := by
  ext a b
  have e (i) : ∑ j, Q i j (a i,b i) (y i,x i) =
      if a i = y i ∧ b i = x i then 1 else 0 := by
    rw [← Matrix.sum_apply,total,Matrix.one_apply]
    simp
  rw [Matrix.sum_apply]
  refine (Fintype.prod_sum (fun i j => Q i j (a i,b i) (y i,x i))).symm.trans ?_
  simp only [e,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one,
    forall_and,Matrix.single_apply]
  simp only [← funext_iff]
  simp [eq_comm]

theorem ProductTest.dual {v : (∀ i, D i) → K} {w : (∀ i, D i) → Ω}
    (h : ProductTest (D := D) (fun i j => (Q i j).map u) (u ∘ v) w)
    (norm : w ⬝ᵥ (u ∘ v) = 1)
    (idem : ∀ i j, Q i j * Q i j = Q i j)
    (total : ∀ i, ∑ j, Q i j = 1) :
    ∃ g : (∀ i, D i) → K, u ∘ g = w := by
  obtain ⟨x,hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra! z
    simp [dotProduct,z] at norm
  suffices d : ∀ y, ∃ g, u g = w y by
    choose g hg using d
    exact ⟨g,funext hg⟩
  intro y
  have s (j : ∀ i, J i) : Follows (u ∘ v) w ((piece Q x y j).map u) := by
    have e : (piece Q x y j).map u =
        kron (fun i => (sample (Q i (j i)) (y i,x i)).map u) := by
      ext
      simp [piece,kron]
    rw [e]
    apply h
    intro i
    refine ⟨j i,?_⟩
    let v := flat (sample (Q i (j i)) (y i,x i))
    exact (Follows.act u (Q i (j i)) v).symm.trans
      (congrArg (u ∘ ·) (sampling (idem i (j i)) (y i,x i)))
  choose a ha using fun j => expectation u x hx (piece Q x y j) (s j)
  refine ⟨(∑ j, a j) / v x, ?_⟩
  rw [map_div₀,div_eq_iff ((map_ne_zero u).mpr hx),map_sum]
  have hc : ∑ j, (piece Q x y j).map u = Matrix.single y x (1 : Ω) := by
    change ∑ j, u.mapMatrix (piece Q x y j) = _
    rw [← map_sum,unit_sum total]
    change (Matrix.single y x (1 : K)).map u = _
    ext
    simp [Matrix.single_apply]
  simp only [ha,← dotProduct_sum,← Matrix.sum_mulVec,hc]
  simp only [Matrix.single_mulVec_eq,dotProduct_smul,one_mul,dotProduct_single,mul_one,
    smul_eq_mul,Function.comp_apply,mul_comm]

end Holant.Oracle.Chart.Weyl
