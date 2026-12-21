import Framework.BundleClosure

/-! The projective wreath embedding, expressed on the orbit sets of the completed transfer monoids. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Framework.Bundles
open Matrix Rows Structure

variable {I B D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {X Y : I → Matrix (B → D) (B → D) ℂ}

abbrev direction (F : Alphabet D) (B : Type) [Fintype B] [DecidableEq B] :=
  directions (completed (Cut.transfers F B))

theorem lift (σ : Equiv.Perm I)
    (h : ∀ i, X i ∈ units (completed (Cut.transfers F B))) :
    flat σ X ∈ units (completed (Cut.transfers F (I × B))) :=
  ⟨closed σ (fun i => (h i).1),
    (unit σ (fun i => (h i).2)).map (reindexAlgEquiv ℂ ℂ (Equiv.curry I B D).symm)⟩

theorem classes [Nonempty B] [Nontrivial D] {σ τ : Equiv.Perm I}
    (h : ∀ i, IsUnit (Y i)) :
    scalarOrbit (flat σ X)=scalarOrbit (flat τ Y) ↔
    σ=τ ∧ ∀ i, scalarOrbit (X i)=scalarOrbit (Y i) := by
  rw [← wreath (σ := σ) (τ := τ) (X := X) h,scalarOrbit_eq_iff,scalarOrbit_eq_iff]
  let e := reindexAlgEquiv ℂ ℂ (Equiv.curry I B D).symm
  constructor
  · rintro ⟨c,p,k⟩
    refine ⟨c,p,e.injective ?_⟩
    rw [map_smul];exact k
  rintro ⟨c,p,k⟩
  refine ⟨c,p,?_⟩
  have a := congrArg e k
  rwa [map_smul] at a

theorem embedding (F : Alphabet D) (I B : Type) [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Nonempty B] [Nontrivial D] :
    Nonempty ((Equiv.Perm I × (I → direction F B)) ↪ direction F (I × B)) := by
  have choose (z : direction F B) :
      ∃ M ∈ units (completed (Cut.transfers F B)), scalarOrbit M=z.val := z.property
  choose pick h k using choose
  refine ⟨⟨fun z => ⟨_,_,lift z.1 (fun i => h (z.2 i)),rfl⟩,?_⟩⟩
  rintro ⟨σ,x⟩ ⟨τ,y⟩ e
  have w : scalarOrbit (flat σ (fun i => pick (x i)))=
      scalarOrbit (flat τ (fun i => pick (y i))) := congrArg Subtype.val e
  obtain ⟨rfl,t⟩ := (classes (fun i => (h (y i)).2)).mp w
  exact Prod.ext rfl (funext fun i => Subtype.ext ((k (x i)).symm.trans ((t i).trans (k (y i)))))

end Holant.Framework.Bundles
