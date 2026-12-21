import Framework.Projective
import Framework.Cuts

/-!
# The row on a cut

The matrix monoid is an input to this construction. Its singular elements
are retained when the cone of its units is tested. The finite-union
argument is the one in Holant.BinaryRowFinite with an arbitrary matrix
size in place of the state space of a single wire.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Framework.Rows
open Matrix Structure Interpolation

variable {D : Type} [Fintype D] [DecidableEq D]

def units (S : Submonoid (Matrix D D ℂ)) : Submonoid (Matrix D D ℂ) where
  carrier := {X | X ∈ S ∧ IsUnit X}
  one_mem' := ⟨S.one_mem, isUnit_one⟩
  mul_mem' a b := ⟨S.mul_mem a.1 b.1, a.2.mul b.2⟩

def directions (S : Submonoid (Matrix D D ℂ)) :=
  scalarOrbit '' (units S : Set (Matrix D D ℂ))

def boundary (S : Submonoid (Matrix D D ℂ)) : Set (Matrix D D ℂ) :=
  {X | tab X ∈ cone (tab '' (units S : Set (Matrix D D ℂ)))}

variable {S : Submonoid (Matrix D D ℂ)} {X Y : Matrix D D ℂ}

theorem include_unit (hx : X ∈ units S) : X ∈ boundary S :=
  subset_cone _ ⟨X, hx, rfl⟩

theorem zero_mem (S : Submonoid (Matrix D D ℂ)) : 0 ∈ boundary S := by
  have h := cone_smul (show tab 1 ∈ cone (tab '' (units S : Set (Matrix D D ℂ))) from
    include_unit ((units S).one_mem)) 0
  rw [zero_smul] at h
  exact h

theorem closed_mul (hx : X ∈ boundary S) (hy : Y ∈ boundary S) : X*Y ∈ boundary S := by
  apply right_cone Y _ hx
  rintro A ⟨U, hU, hA⟩
  apply left_cone A _ hy
  rintro B ⟨V, hV, hB⟩
  exact subset_cone _ ⟨U * V, (units S).mul_mem hU hV,
    by rw [tab_inj hA, tab_inj hB]⟩

def completed (S : Submonoid (Matrix D D ℂ)) : Submonoid (Matrix D D ℂ) where
  carrier := boundary S
  one_mem' := include_unit ((units S).one_mem)
  mul_mem' := closed_mul

theorem closed_inv (u : (Matrix D D ℂ)ˣ) (h : u.val ∈ boundary S) :
    (u⁻¹).val ∈ boundary S := by
  have k := (positive_hull (point_regular (Units.coeHom (Matrix D D ℂ))) u).2
  intro P hp
  apply k P
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [point, map_pow]
  have mem : u.val ^ (n+1) ∈ boundary S := (completed S).pow_mem h _
  exact mem P hp

theorem closed_transpose (tr : ∀ M ∈ S, Mᵀ ∈ S)
    (h : X ∈ boundary S) : Xᵀ ∈ boundary S := by
  intro P hp
  have k := h (MvPolynomial.rename Prod.swap P) (by
    rintro _ ⟨a, _, ⟨M, hM, rfl⟩, rfl⟩
    rw [MvPolynomial.eval_rename]
    have ht : Mᵀ ∈ units S := by
      refine ⟨tr _ hM.1, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hM.2
    exact hp _ ⟨a, _, ⟨Mᵀ, ht, rfl⟩, rfl⟩)
  rw [MvPolynomial.eval_rename] at k
  exact k

theorem outside (hx : X ∈ S) (h : X ∉ boundary S) : X ≠ 0 ∧ X.det = 0 := by
  refine ⟨fun hz => h (hz.symm ▸ zero_mem S), ?_⟩
  by_contra hn
  exact h (include_unit ⟨hx, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)⟩)

theorem equations (S : Submonoid (Matrix D D ℂ)) :
    ∃ t : Finset (MvPolynomial (D × D) ℂ), ∀ M : Matrix D D ℂ,
      M ∈ boundary S ↔ ∀ P ∈ t, MvPolynomial.eval (tab M) P = 0 := by
  obtain ⟨t, ht⟩ := finite_equations (scaling (tab '' (units S : Set (Matrix D D ℂ))))
  exact ⟨t, fun M => ht (tab M)⟩


section Union
omit [Fintype D] [DecidableEq D]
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


end Union

theorem finite_boundary (fin : (directions S).Finite) (hx : X ≠ 0) :
    X ∈ boundary S ↔ X ∈ ⋃₀ directions S := by
  constructor
  · intro h
    have sub : scaling (tab '' (units S : Set (Matrix D D ℂ))) ⊆
        tab '' ⋃₀ (insert (scalarOrbit 0) (directions S)) := by
      rintro _ ⟨a, _, ⟨M, hm, rfl⟩, rfl⟩
      by_cases ha : a = 0
      · refine ⟨0, ⟨_, Set.mem_insert _ _, 1, one_ne_zero, one_smul _ _⟩, ?_⟩
        rw [ha, zero_smul]
        rfl
      · exact ⟨a • M, ⟨_, Set.mem_insert_of_mem _
          (show scalarOrbit M ∈ directions S from ⟨M,hm,rfl⟩), a, ha, rfl⟩, rfl⟩
    obtain ⟨L, hl, hm⟩ := hull_finite_classes (fin.insert (scalarOrbit 0)) (hull_mono sub h)
    rcases hl with h0 | hL
    · subst L
      obtain ⟨c, _, hcr⟩ := scalarOrbit_hull hx hm
      rw [smul_zero] at hcr
      exact (hx hcr.symm).elim
    · obtain ⟨M, hM, rfl⟩ := hL
      exact ⟨_, ⟨M, hM, rfl⟩, scalarOrbit_hull hx hm⟩
  · rintro ⟨_, ⟨M, hm, rfl⟩, c, _, rfl⟩
    exact cone_smul (include_unit hm) c

theorem singular_outside (fin : (directions S).Finite)
    (hx : X ≠ 0) (hs : X.det = 0) : X ∉ boundary S := by
  intro h
  obtain ⟨_, ⟨M, hm, rfl⟩, a, ha, rfl⟩ := (finite_boundary fin hx).mp h
  rw [Matrix.det_smul] at hs
  exact mul_ne_zero (pow_ne_zero _ ha) ((Matrix.isUnit_iff_isUnit_det _).mp hm.2).ne_zero hs

theorem one_wire_classes (F : Alphabet D) :
    directions (ordinaryMonoid F) = ordinaryClasses F := by
  unfold directions ordinaryClasses
  congr 1
  exact Set.ext fun _ => mem_invertibleOrdinary_iff.symm

theorem one_wire_boundary (F : Alphabet D) :
    boundary (ordinaryMonoid F) = ordinaryCone F := by
  ext X
  rw [ordinaryCone_iff]
  have e : (units (ordinaryMonoid F) : Set (Matrix D D ℂ)) = invertibleOrdinary F :=
    Set.ext fun _ => mem_invertibleOrdinary_iff.symm
  change tab X ∈ cone _ ↔ _
  rw [e]

end Holant.Framework.Rows
