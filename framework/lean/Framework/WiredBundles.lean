import Framework.Wreath

/-! Placing transfers on actual disjoint bundles and permuting their output ends uses ordinary diagrams only. Uncurrying conjugates the product by a single permutation matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Bundles
open Matrix

variable {I B D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
variable {F : Alphabet D} {X Y : I → Matrix (B → D) (B → D) ℂ}

def ends (σ : Equiv.Perm I) : I × (B × Bool) ≃ (I × B) × Bool where
  toFun z := ((if z.2.2 then σ z.1 else z.1,z.2.1),z.2.2)
  invFun z := (if z.2 then σ.symm z.1.1 else z.1.1,z.1.2,z.2)
  left_inv := by rintro ⟨i,j,_|_⟩ <;> simp
  right_inv := by rintro ⟨⟨i,j⟩,_|_⟩ <;> simp

def flat (σ : Equiv.Perm I) (X : I → Matrix (B → D) (B → D) ℂ) :=
  reindex (Equiv.curry I B D).symm (Equiv.curry I B D).symm (wire σ X)

theorem ordinary (σ : Equiv.Perm I) (h : ∀ i, X i ∈ Cut.ordinary F B) :
    flat σ X ∈ Cut.ordinary F (I × B) := by
  choose G hg using h
  refine ⟨Glue.rename (Glue.gather G) (ends σ),?_⟩
  ext x y
  rw [Cut.transfer,Matrix.of_apply,Glue.eval_rename,Glue.gather_eval]
  change _=∏ i, X i (fun b => x (i,b)) (fun b => y (σ i,b))
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hg i,Cut.transfer,Matrix.of_apply]
  apply congrArg (G i).eval
  funext ⟨b,t⟩
  cases t <;> rfl

variable [Fintype B] [DecidableEq B]

theorem actual (σ : Equiv.Perm I)
    (h : ∀ i, X i ∈ Cut.ordinary F B ∧ IsUnit (X i)) :
    flat σ X ∈ Cut.ordinary F (I × B) ∧ IsUnit (flat σ X) := by
  refine ⟨ordinary σ (fun i => (h i).1),?_⟩
  exact (unit σ (fun i => (h i).2)).map (reindexAlgEquiv ℂ ℂ (Equiv.curry I B D).symm)

theorem flat_product (σ τ : Equiv.Perm I) :
    flat σ X * flat τ Y=flat (σ.trans τ) (fun i => X i * Y (σ i)) := by
  exact (map_mul (reindexAlgEquiv ℂ ℂ (Equiv.curry I B D).symm) (wire σ X) (wire τ Y)).symm.trans
    (congrArg _ (product σ τ X Y))

end Holant.Framework.Bundles
