import Holant.ChannelFlagCandidates

/-!
# One moment per subspace

The LP addresses subspaces using tuples of as many vectors as the
dimension. Repeated names give repeated constraints. A consistent moment
table determines a unique rounded flag, wherever that table occurs.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

open scoped Classical

abbrev Testers (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Index K V → V

def test (K : Type) [Field K] [Module K V] (r : Testers K V) :=
  Submodule.span K (Set.range r)

variable [FiniteDimensional K V]

theorem tests_cover (U : Submodule K V) : ∃ r : Testers K V, test K r = U := by
  let b := finBasis K U
  let r : Testers K V := fun i =>
    if h : i.val < finrank K U then (b ⟨i.val,h⟩).val else 0
  have hr : test K r ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold r
    split
    · exact Subtype.property _
    · exact U.zero_mem
  have hb (j : Fin (finrank K U)) : (b j).val ∈ test K r := by
    let i : Index K V := ⟨j.val,j.isLt.trans_le U.finrank_le⟩
    apply Submodule.subset_span
    refine ⟨i,?_⟩
    simp [r,i]
  refine ⟨r,hr.antisymm fun v hv => ?_⟩
  let u : U := ⟨v,hv⟩
  have e : (∑ i, b.repr u i • (b i).val) = v := by
    have h := congrArg U.subtype (b.sum_repr u)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

variable [Finite V]

def Moments (m : Testers K V → ℝ) (z : Flag K V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Law I) (x : I → Flag K V),
    z = p.center x ∧ ∀ r, m r = p.avg (fun i => volume (restrict (x i) (test K r)))

theorem Moments.unique {m : Testers K V → ℝ} {z w : Flag K V}
    (h : Moments m z) (g : Moments m w) : z = w := by
  obtain ⟨I,_,p,x,rfl,hx⟩ := h
  obtain ⟨J,_,q,y,rfl,hy⟩ := g
  refine Law.Agree.centers ?_
  intro U
  obtain ⟨r,rfl⟩ := tests_cover U
  exact (hx r).symm.trans (hy r)

def rounded (m : Testers K V → ℝ) : Flag K V :=
  if h : ∃ z, Moments m z then h.choose
  else frame (Module.finBasis K V) (fun _ => 0) (by intro i; norm_num)

theorem rounded_eq {m : Testers K V → ℝ} {z : Flag K V} (h : Moments m z) : rounded m = z := by
  have e : ∃ z, Moments m z := ⟨_,h⟩
  unfold rounded
  split
  · rename_i e'
    exact e'.choose_spec.unique h
  · contradiction

end Holant.Channel.Filtration
