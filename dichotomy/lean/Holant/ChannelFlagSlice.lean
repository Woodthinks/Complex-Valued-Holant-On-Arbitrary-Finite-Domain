import Holant.ChannelFlagCost

/-!
# Restricted volumes

Restriction to a subspace preserves the height axioms. On a sublevel
space of a second flag, its volume is a prefix sum in a common basis.
For arbitrary subspaces a second common basis, chosen *inside* the
subspace, gives the convexity inequality without exterior coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

def level (z : Flag K V) (u : ℝ) (hu : -2 ≤ u) : Submodule K V where
  carrier := {v | z.ht v ≤ u}
  zero_mem' := z.zero.trans_le hu
  add_mem' a b := (z.add _ _).trans (max_le a b)
  smul_mem' a v h := (z.smul a v).trans h

def restrict (x : Flag K V) (U : Submodule K V) : Flag K U where
  ht v := x.ht v.val
  zero := x.zero
  lower v h := x.lower v.val (fun e => h (Subtype.ext e))
  upper v := x.upper v.val
  add v w := x.add v.val w.val
  smul a v := x.smul a v.val

variable [Fintype I] {x y z : Flag K V} {b : Basis I K V}

theorem sum_cut {M : Type} [AddCommMonoid M] (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i : {i // p i}, f i.val = ∑ i ∈ univ.filter p, f i :=
  (Finset.sum_subtype _ (by simp) f).symm

theorem slice_basis (hx : Adapted x b) (hz : Adapted z b) {u : ℝ} (hu : -2 ≤ u) :
    ∃ c : Basis {i // z.ht (b i) ≤ u} K (level z u hu),
      Adapted (restrict x _) c ∧ ∀ i, (c i).val = b i.val := by
  let p := fun i => z.ht (b i) ≤ u
  let U := level z u hu
  let g : {i // p i} → U := fun i => ⟨b i.val,i.property⟩
  have e (v : U) : ∑ i, b.repr v.val i.val • g i = v := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i : {i // p i}, b.repr v.val i.val • b i.val = v.val
    rw [sum_cut p (fun i => b.repr v.val i • b i)]
    refine Eq.trans (Finset.sum_subset (filter_subset _ _) ?_) (b.sum_repr _)
    intro i hi hn
    have h : b.repr v.val i = 0 := by
      by_contra ne
      exact hn (mem_filter.mpr ⟨hi,(hz _ _ ne).trans v.property⟩)
    rw [h,zero_smul]
  have lin : LinearIndependent K g :=
    LinearIndependent.of_comp U.subtype (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have span : ⊤ ≤ Submodule.span K (Set.range g) := by
    intro v _
    rw [← e v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  let c := Basis.mk lin span
  have ec : ⇑c = g := Basis.coe_mk _ _
  refine ⟨c,?_,fun i => by rw [ec]⟩
  intro v i h
  rw [ec]
  apply hx v.val i.val
  have e' : ∑ l, b.repr v.val l.val • c l = v := by rw [ec]; exact e _
  have r := congrArg (fun w => c.repr w i) e'
  simp [map_sum,Finsupp.finsetSum_apply,Basis.repr_self] at r
  rw [Finset.sum_eq_single_of_mem i (mem_univ i),Finsupp.single_eq_same] at r
  · exact r.symm ▸ h
  · exact fun j _ hji => Finsupp.single_eq_of_ne hji.symm

variable [Finite V] [FiniteDimensional K V]

theorem volume_slice (hx : Adapted x b) (hz : Adapted z b) {u : ℝ} (hu : -2 ≤ u) :
    volume (restrict x (level z u hu)) =
      ∑ i ∈ univ.filter (fun i => z.ht (b i) ≤ u), x.ht (b i) := by
  obtain ⟨c,hc,he⟩ := slice_basis hx hz hu
  rw [volume_eq hc,← sum_cut _ (fun i => x.ht (b i))]
  exact Finset.sum_congr rfl fun i _ => congrArg x.ht (he i)

theorem mixed_volume {a d : ℝ} (h : ∀ v, z.ht v ≤ a*x.ht v + d*y.ht v) :
    volume z ≤ a*volume x + d*volume y := by
  rw [volume_eq (first_common x y),volume_eq (second_common x y),Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact (volume_le z _).trans (Finset.sum_le_sum fun i _ => h _)

theorem mixed_slice {a d : ℝ} (h : ∀ v, z.ht v ≤ a*x.ht v + d*y.ht v) (U : Submodule K V) :
    volume (restrict z U) ≤ a*volume (restrict x U) + d*volume (restrict y U) :=
  mixed_volume (fun v => h v.val)

end Holant.Channel.Filtration
