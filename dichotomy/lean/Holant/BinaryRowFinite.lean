import Holant.BinaryRowMonoid

/-! In the finite projective rows, taking the affine closure adds only
the origin to the union of the projective classes. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Structure
open Interpolation

private theorem hull_union_cases {I : Type} {x : I → ℂ} {S T : Set (I → ℂ)}
    (h : x ∈ hull (S ∪ T)) : x ∈ hull S ∨ x ∈ hull T := by
  by_cases hs : x ∈ hull S
  · exact Or.inl hs
  right
  intro Q hQ
  by_contra hne
  apply hs
  intro P hP
  have e := h (P * Q) (by
    rintro y (hy | hy)
    · rw [map_mul, hP y hy, zero_mul]
    · rw [map_mul, hQ y hy, mul_zero])
  rw [map_mul] at e
  exact (mul_eq_zero.mp e).resolve_right hne

variable {D : Type}

private theorem hull_finite_classes {L : Set (Set (Matrix D D ℂ))} {M : Matrix D D ℂ}
    (fin : L.Finite) (h : tab M ∈ hull (tab '' (⋃₀ L))) :
    ∃ S ∈ L, tab M ∈ hull (tab '' S) := by
  induction L, fin using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty, Set.image_empty] at h
    have e : (1 : ℂ) = 0 := by simpa only [map_one] using h 1 (by simp)
    exact (one_ne_zero e).elim
  | @insert S L _ _ ih =>
    rw [Set.sUnion_insert, Set.image_union] at h
    rcases hull_union_cases h with hs | hl
    · exact ⟨S, Set.mem_insert _ _, hs⟩
    · obtain ⟨T, ht, hT⟩ := ih hl
      exact ⟨T, Set.mem_insert_of_mem _ ht, hT⟩

private theorem scalarOrbit_hull {M N : Matrix D D ℂ} (hm : M ≠ 0)
    (h : tab M ∈ hull (tab '' scalarOrbit N)) : M ∈ scalarOrbit N := by
  have nz : tab M ≠ 0 := fun e => hm (tab_inj (B := 0) e)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp nz
  change tab M a ≠ 0 at ha
  have hn : tab N a ≠ 0 := by
    intro e
    apply ha
    apply (Regular.var a).transfer h
    rintro _ ⟨_, ⟨c, _, rfl⟩, rfl⟩
    change c * tab N a = 0
    rw [e, mul_zero]
  have cross (u : D × D) : tab M a * tab N u = tab M u * tab N a := by
    apply sub_eq_zero.mp
    apply (((Regular.var a).mul (Regular.const (tab N u))).sub
      ((Regular.var u).mul (Regular.const (tab N a)))).transfer h
    rintro _ ⟨_, ⟨c, _, rfl⟩, rfl⟩
    change c * tab N a * tab N u - c * tab N u * tab N a = 0
    rw [mul_right_comm, sub_self]
  refine ⟨tab M a / tab N a, div_ne_zero ha hn, ?_⟩
  apply tab_inj
  funext u
  change tab M a / tab N a * tab N u = tab M u
  rw [div_mul_eq_mul_div, div_eq_iff hn]
  exact cross u

variable [Fintype D] [DecidableEq D] {F : Alphabet D} {M : Matrix D D ℂ}

theorem ordinaryCone_iff_of_finite (fin : (ordinaryClasses F).Finite) :
    M ∈ ordinaryCone F ↔ M = 0 ∨ M ∈ ⋃₀ ordinaryClasses F := by
  constructor
  · intro h
    by_cases hm : M = 0
    · exact Or.inl hm
    obtain ⟨S, hS, hs⟩ := hull_finite_classes fin h
    obtain ⟨N, hN, rfl⟩ := hS
    exact Or.inr ⟨scalarOrbit N, ⟨N, hN, rfl⟩, scalarOrbit_hull hm hs⟩
  · rintro (rfl | h)
    · exact zero_mem_ordinaryCone F
    · exact subset_hull _ ⟨M, h, rfl⟩

theorem outside_ordinaryCone_iff_of_finite (fin : (ordinaryClasses F).Finite)
    (h : M ∈ ordinary F) : M ∉ ordinaryCone F ↔ M ≠ 0 ∧ M.det = 0 := by
  refine ⟨outside_ordinaryCone h, ?_⟩
  rintro ⟨hn, hd⟩ hm
  obtain ⟨_, ⟨N, hN, rfl⟩, ⟨a, ha, rfl⟩⟩ :=
    ((ordinaryCone_iff_of_finite fin).mp hm).resolve_left hn
  rw [Matrix.det_smul] at hd
  exact mul_ne_zero (pow_ne_zero _ ha) hN.2 hd

end Holant.Structure
