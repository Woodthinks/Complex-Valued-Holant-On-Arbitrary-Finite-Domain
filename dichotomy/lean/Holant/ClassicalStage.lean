import Holant.ClassicalPair

/-!
# A local structural step for each actual directed gate

The alternatives apply directly to any nonzero available gate. The
normalizing scalar is shared by all positions. The terminal conclusion
returns actual coefficient matrices or complete, physically registered
Pauli lines at each nontrivial position.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

namespace Assembly

open Change

variable {C D I : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  {P : ∀ i, Placement C D (B i)}
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)} {f : Config B → ℂ}

omit [DecidableEq D] [Nonempty D] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem Available.scale (hf : Available P S f) (c : ℂ) :
    Available P S (c • f) := by
  have he : array P (c • f) = (c * star c) • array P f := by
    ext x y
    simp only [array,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,star_mul]
    ring
  rw [Available,he]
  exact OpenCone.smul hf _

omit [∀ i, Nonempty (B i)] in
theorem normalize (hf : f ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ NormOne (c • f) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  let m := ∑ a, Complex.normSq (f a)
  have hm : 0 < m := Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨x,Finset.mem_univ _,Complex.normSq_pos.mpr hx⟩
  let c : ℂ := (Real.sqrt m : ℂ)⁻¹
  have h : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne')
  have he : c * star c = (m : ℂ)⁻¹ := by
    unfold c
    rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← pow_two,← Complex.ofReal_pow,
      Real.sq_sqrt hm.le]
  refine ⟨c,hc,?_⟩
  have ht : ∑ a, f a * star (f a) = (m : ℂ) := by
    simp only [m,Complex.star_def,Complex.mul_conj,Complex.ofReal_sum]
  calc
    ∑ a, (c • f) a * star ((c • f) a) = (c * star c) * ∑ a, f a * star (f a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Pi.smul_apply,smul_eq_mul,star_mul]
      ring
    _ = 1 := by rw [he,ht,inv_mul_cancel₀ h]

variable [∀ i, DecidableEq (B i)]

def Stage (P : ∀ i, Placement C D (B i)) (S : Set (Gate A D)) (f : Config B → ℂ) :=
  (∃ j, ∃ R : Active P S f j, R.dim < Fintype.card (B j)) ∨
    Nonempty (Refinement P S f) ∨
    (Ready f ∧ ∀ j, 1 < Fintype.card (B j) →
      (∃ i, Nonempty (Paired f i j)) ∨ Registered S (P j))

theorem Available.stage (hf : Available P S f) (H : Physical S) (hn : NormOne f) :
    Stage P S f := by
  classical
  rcases hf.alternative H hn with ⟨j,hj⟩|h|h
  · obtain ⟨R⟩ := hf.active hn j
    exact Or.inl ⟨j,R,R.rank ▸ hj⟩
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨h,fun j hd => ?_⟩)
  by_cases hp : ∃ i, i ≠ j ∧ h.ranks.rank {i,j} = 1
  · obtain ⟨i,hi,hr⟩ := hp
    exact Or.inl ⟨i,h.paired hd hi hr⟩
  exact Or.inr (hf.unpaired H h hd (fun i hi he => hp ⟨i,hi,he⟩))

end Assembly

namespace Input

variable {C D : Type} [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] {A : Bundle C} {S : Set (Gate A D)}
  {T : Gate A D}

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem live (h : T ≠ 0) : array T ≠ 0 := by
  intro hz
  apply h
  ext x y
  let u : Change.Config (Labels A D) := fun i => if i.2 then y i.1 else x i.1
  exact congrFun hz u

theorem stage (H : Physical S) (hT : OpenCone S A T) (h : T ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Assembly.Stage (position A D) S (c • array T) := by
  obtain ⟨c,hc,hn⟩ := Assembly.normalize (live h)
  exact ⟨c,hc,((available H hT).scale c).stage H hn⟩

end Input

end Holant.Pauli

