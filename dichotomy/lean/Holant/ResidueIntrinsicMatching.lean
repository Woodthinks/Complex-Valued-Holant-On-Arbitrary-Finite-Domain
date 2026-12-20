import Holant.MachineWeylTensor

/-! Recognition of a projective operator by a product transport.

Let A be the single-position orbit of a vector and B its two-position
orbit. A dual family extracts the latter's coefficients. If a nonzero
mixed coefficient forces a projective equality and two equalities
cannot share just one output label, a decomposable transport selects
a single line. The test only uses the primal vector. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix
open scoped Classical

variable {I J L k V : Type} [Field k] [Fintype I] [Fintype J] [Fintype L]
  [AddCommGroup V] [Module k V]
  {A : I → V} {B : J → L → V} {d : J → L → V →ₗ[k] k}


def Related (a b : V) : Prop := ∃ c : k, c ≠ 0 ∧ a = c • b

structure Matching (A : I → V) (B : J → L → V) (d : J → L → V →ₗ[k] k) : Prop where
  extract : ∀ j l j' l', d j l (B j' l') = if j = j' ∧ l = l' then 1 else 0
  follows : ∀ i j l, d j l (A i) ≠ 0 → Related (k := k) (A i) (B j l)
  left : ∀ i i' j j' l, Related (k := k) (A i) (B j l) →
    Related (k := k) (A i') (B j' l) → j = j'
  right : ∀ i i' j l l', Related (k := k) (A i) (B j l) →
    Related (k := k) (A i') (B j l') → l = l'

namespace Matching
variable (h : Matching A B d)

include h in
omit [Fintype I] in
theorem coefficient (b : J → L → k) (j : J) (l : L) :
    d j l (∑ u, ∑ v, b u v • B u v) = b j l := by
  simp only [map_sum,map_smul,smul_eq_mul,h.extract]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro u _ ne
    simp [Ne.symm ne]

include h in
theorem occurs {a : I → k} {b : J → L → k}
    (eq : ∑ i,a i • A i = ∑ j,∑ l,b j l • B j l)
    (j : J) (l : L) (nz : b j l ≠ 0) : ∃ i,Related (k := k) (A i) (B j l) := by
  by_contra! no
  apply nz
  rw [← h.coefficient b j l,← eq,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have zero : d j l (A i) = 0 := Classical.byContradiction fun ne => no i (h.follows i j l ne)
  rw [map_smul,zero,smul_zero]

include h in
theorem pure_factor {a : I → k} {b : J → k} {c : L → k}
    (eq : ∑ i,a i • A i = ∑ j,∑ l,(b j * c l) • B j l)
    (j : J) (l : L) (bj : b j ≠ 0) (cl : c l ≠ 0) :
    (∀ u,u ≠ j → b u = 0) ∧ (∀ v,v ≠ l → c v = 0) ∧
      ∃ i,Related (k := k) (A i) (B j l) := by
  obtain ⟨i,tied⟩ := h.occurs (b := fun u v => b u * c v) eq j l (mul_ne_zero bj cl)
  refine ⟨?_,?_,i,tied⟩
  · intro u ne
    by_contra bu
    obtain ⟨i',g⟩ := h.occurs (b := fun u v => b u * c v) eq u l (mul_ne_zero bu cl)
    exact ne (h.left i' i u j l g tied)
  · intro v ne
    by_contra cv
    obtain ⟨i',g⟩ := h.occurs (b := fun u v => b u * c v) eq j v (mul_ne_zero bj cv)
    exact ne (h.right i' i j v l g tied)

include h in
theorem detect {a : I → k} {b : J → k} {c : L → k}
    (eq : ∑ i,a i • A i = ∑ j,∑ l,(b j * c l) • B j l)
    (live : ∑ i,a i • A i ≠ 0) : ∃ i, Related (k := k) (∑ u,a u • A u) (A i) := by
  have pick : ∃ j l,b j * c l ≠ 0 := by
    by_contra! no
    exact live (by rw [eq]; simp [no])
  obtain ⟨j,l,nz⟩ := pick
  obtain ⟨bj,cl⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨left,right,i,u,hu,rel⟩ := h.pure_factor eq j l bj cl
  refine ⟨i,b j * c l / u,div_ne_zero nz hu,?_⟩
  rw [eq,rel,smul_smul,div_mul_cancel₀ _ hu]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    intro v _ ne
    simp [right v ne]
  · intro t _ ne
    simp [left t ne]

end Matching

end Holant.Oracle.Chart.Intrinsic
