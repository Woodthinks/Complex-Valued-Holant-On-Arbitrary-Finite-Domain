import Holant.CartanSpot

/-! Projections of all pairs at one vertex form a self-adjoint reversal. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}

namespace Spot
variable (L : Spot R g)

include L in
theorem lonely (i : I) (h : ¬∃ j, j ≠ i) : Subsingleton (K i) := by
  have he : ∅ = ({i} : Finset I)ᶜ := by
    ext j
    simp [show j = i by by_contra hn; exact h ⟨j,hn⟩]
  apply Fintype.card_le_one_iff_subsingleton.mp
  rw [← Matrix.rank_of_isUnit _ (L.full i).isUnit,reduced_opposite g _ (view K ∅) he]
  apply (Matrix.rank_le_card_width _).trans
  simp [Slice]

theorem covers (i : I) (hj : ∃ j, j ≠ i) :
    (⨆ j, LinearMap.range (L.pushTo i j)) = ⊤ := by
  let H := ⨆ j, LinearMap.range (L.pushTo i j)
  let act := (responseAt (one K i) g).comp (Space R g i).subtype
  have he : Shared.shared (directions R g) i ≤ H.map act := by
    apply iSup_le
    intro j
    apply iSup_le
    intro h y hy
    obtain ⟨M,hm,em⟩ := (directions_iff _).mp hy.1
    obtain ⟨N,hn,en⟩ := (directions_iff _).mp hy.2
    refine ⟨⟨M,hm⟩,?_,em⟩
    apply Submodule.mem_iSup_of_mem j
    refine ⟨⟨N,hn⟩,Subtype.ext ?_⟩
    rw [L.push_eq h.symm]
    exact (project_equal h.symm (L.full i) (em.trans en.symm)).symm
  rw [← L.shared i hj] at he
  apply top_unique
  intro x _
  obtain ⟨y,hy,hxy⟩ := he (show act x ∈ directions R g i from ⟨_,x.property,rfl⟩)
  have e : y = x := Subtype.ext ((slot_faithful _ _).mp (L.full i) hxy)
  exact e ▸ hy

abbrev bracket (i : I) := compact (R i) (reduced g (one K i)) (L.mul i)
@[instance_reducible] def form (i : I) := metric g (one K i) (R i) (L.full i)

theorem moves (i j : I) (x y : Space R g j) :
    (L.bracket i).op (L.pushTo i j x) (L.pushTo i j y) =
      L.pushTo i j ((L.bracket j).op (L.pushTo j i (L.pushTo i j y))
        (L.pushTo j i (L.pushTo i j x))) := by
  by_cases h : i = j
  · subst j; simp
  apply Subtype.ext
  rw [L.push_eq h]
  exact project_equal h (L.full i) (moved h (L.push_slot h x) (L.push_slot h y))

theorem separate (i j k : I) (hd : j ≠ k) (x : Space R g j) (y : Space R g k) :
    (L.bracket i).op (L.pushTo i j x) (L.pushTo i k y) = 0 := by
  by_cases h : i = j
  · subst j; simp
  by_cases h' : i = k
  · subst k; simp
  exact Subtype.ext (disjoint_moves (L.full i) h h' hd (L.push_slot h x) (L.push_slot h' y))

def flow : Flow L.bracket L.form where
  F := L.pushTo
  adj := L.push_dot
  cyclic i := metric_cyclic _ _ _ _ (L.mul i)
  triple := L.push_triple
  shared := L.moves
  separate := L.separate
  cover i := by
    by_cases h : ∃ j, j ≠ i
    · exact .inl (L.covers i h)
    right
    intro x y
    apply Subtype.ext
    apply br_zero.mpr
    have := L.lonely i h
    change x.val * y.val = y.val * x.val
    ext a b
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro z _
    rw [Subsingleton.elim a z,Subsingleton.elim b z,mul_comm]

end Spot
end Holant.Pauli.Change
