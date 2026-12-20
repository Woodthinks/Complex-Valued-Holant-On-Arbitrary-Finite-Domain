import Holant.ResidueIntrinsicWords
import Holant.MachineFibreSeedDetector

/-! Splitting off one coordinate of a transported product, without
changing either the ket or its indexing. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}


variable {x : (∀ i,D i) → k} {i : I}

theorem remove_coordinate (B : ∀ i,EndAt D k i) (i : I) :
    letter i (B i) * Weyl.kron (Function.update B i 1) = Weyl.kron B := by
  change Weyl.kron (single i (B i)) * _ = _
  rw [Weyl.kron_mul]
  congr 1
  funext j
  by_cases eq : j = i
  · subst j
    rw [single_here,Function.update_self,Matrix.mul_one]
  rw [single_else _ eq,Function.update_of_ne eq,Matrix.one_mul]

theorem separate_letter (i : I) {A : EndAt D k j}
    (given : Seed.Transported x j s A) :
    ∃ (B : EndAt D k i) (C : ∀ u,EndAt D k u),
      (∀ u,u ∉ s.erase i → C u = 1) ∧ act x j A = together x i B (Weyl.kron C) := by
  obtain ⟨_,M,out,eq⟩ := given
  refine ⟨M i,Function.update M i 1,?_,?_⟩
  · intro u hu
    by_cases e : u = i
    · subst u; rw [Function.update_self]
    rw [Function.update_of_ne e,out _ fun a => hu (Finset.mem_erase.mpr ⟨e,a⟩)]
  change act x j A = (letter i (M i) * Weyl.kron (Function.update M i 1)) *ᵥ x
  rw [remove_coordinate]
  exact eq

theorem transport_letter (hi : i ∈ s) (A : EndAt D k j) (ha : A ≠ 0)
    (B : EndAt D k i) (C : ∀ u,EndAt D k u)
    (away : ∀ u,u ∉ s.erase i → C u = 1)
    (eq : act x j A = together x i B (Weyl.kron C)) : Seed.Transported x j s A := by
  refine ⟨ha,fun u => single i B u * C u,?_,?_⟩
  · intro u hu
    have ne : u ≠ i := fun e => hu (e.symm ▸ hi)
    change single i B u * C u = 1
    rw [single_else B ne,Matrix.one_mul,away u fun a => hu (Finset.mem_erase.mp a).2]
  rw [← Weyl.kron_mul]
  exact eq

theorem expansion {E F G : Type} [AddCommGroup E] [Module k E] [AddCommGroup F]
    [Module k F] [AddCommGroup G] [Module k G] {α β : Type} [Fintype α] [Fintype β]
    (Q : E →ₗ[k] F →ₗ[k] G) {b : E} {c : F} {v : α → E} {w : β → F}
    {a : α → k} {d : β → k} (eb : b = ∑ r,a r • v r) (ec : c = ∑ u,d u • w u) :
    Q b c = ∑ r,∑ u,(a r*d u) • Q (v r) (w u) := by
  rw [eb,map_sum,LinearMap.sum_apply,ec]
  simp only [map_smul,LinearMap.smul_apply,map_sum,smul_smul,mul_comm]

end Holant.Oracle.Chart.Intrinsic
