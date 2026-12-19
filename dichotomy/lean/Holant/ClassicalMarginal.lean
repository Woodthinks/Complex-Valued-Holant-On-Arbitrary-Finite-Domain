import Holant.ClassicalDensity

/-!
# Partial traces and rebracketing

The identities are proved by bijections of complement assignments.
They apply to arbitrary supports with no faithfulness assumption.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {s t u w : Finset I}
  [Fintype X] [Fintype Y] [Fintype Z]
  (f : Config D → ℂ)

omit [Fintype X] in
theorem reduced_left (A : Bundle D s X) (B : Bundle D t Y)
    (hd : Disjoint s t) (hu : u = s ∪ t) :
    left (reduced f (A.pair B hd hu)) = reduced f A := by
  have hc : Disjoint t uᶜ := by
    rw [Finset.disjoint_left]
    intro i hi
    simp [hu,hi]
  have he : sᶜ = t ∪ uᶜ := by
    ext i
    by_cases hi : i ∈ s
    · simp [hu,hi,Finset.disjoint_left.mp hd hi]
    simp [hu,hi,Classical.em]
  let C := view D uᶜ
  let E := A.pair B hd hu
  let F := B.pair C hc he
  have hxyz (x : X) (y : Y) (z : Slice D uᶜ) :
      (E.split C rfl).symm ((x,y),z) = (A.split F rfl).symm (x,y,z) := by
    apply (A.split F rfl).injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨hxy,hz⟩ := E.read_split C rfl (x,y) z
    have hxy' : (A.read ((E.split C rfl).symm ((x,y),z)),B.read ((E.split C rfl).symm ((x,y),z))) = (x,y) := hxy
    obtain ⟨hx,hy⟩ := Prod.mk.inj hxy'
    exact Prod.ext hx (Prod.ext hy hz)
  ext x x'
  rw [left,Matrix.of_apply,reduced_entry f A F rfl,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [reduced_entry f E C rfl]
  exact Finset.sum_congr rfl fun z _ => by rw [hxyz x y z,hxyz x' y z]

omit [Fintype X] [Fintype Y] in
theorem reduced_map (A : Bundle D s X) (B : Bundle D s Y) (e : X → Y)
    (h : ∀ a, e (A.read a) = B.read a) (x x' : X) :
    reduced f A x x' = reduced f B (e x) (e x') := by
  have he : ⇑(A.equiv B) = e := by
    funext i
    obtain ⟨a,rfl⟩ := A.onto i
    rw [A.equiv_read,h]
  rw [reduced_submatrix f A B,Matrix.submatrix_apply,he]

omit [Fintype Y] in
theorem reduced_right (A : Bundle D s X) (B : Bundle D t Y)
    (hd : Disjoint s t) (hu : u = s ∪ t) :
    right (reduced f (A.pair B hd hu)) = reduced f B := by
  have hu' : u = t ∪ s := by rw [hu,Finset.union_comm]
  rw [← reduced_left f B A hd.symm hu']
  ext y z
  exact Finset.sum_congr rfl fun x _ => reduced_map f _ _ Prod.swap (fun _ => rfl) _ _

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem reduced_reassociate (A : Bundle D s (X × Y × Z)) (B : Bundle D s ((X × Y) × Z))
    (h : ∀ a, (Equiv.prodAssoc X Y Z) (B.read a) = A.read a) :
    reassociate (reduced f B) = reduced f A := by
  ext ⟨x,y,z⟩ ⟨x',y',z'⟩
  exact reduced_map f B A (Equiv.prodAssoc X Y Z) h ((x,y),z) ((x',y'),z')

omit [Fintype X] [Fintype Z] in
theorem reduced_skip (A : Bundle D s (X × Z)) (Y' : Bundle D t Y)
    (B : Bundle D u ((X × Y) × Z))
    (h : ∀ a, ((B.read a).1.1,(B.read a).2) = A.read a)
    (hy : ∀ a, (B.read a).1.2 = Y'.read a)
    (hd : Disjoint s t) (hu : u = s ∪ t) :
    skip (reduced f B) = reduced f A := by
  rw [← reduced_left f A Y' hd hu]
  ext ⟨x,z⟩ ⟨x',z'⟩
  exact Finset.sum_congr rfl fun y _ =>
    reduced_map f B (A.pair Y' hd hu) (fun p => ((p.1.1,p.2),p.1.2))
      (fun a => Prod.ext (h a) (hy a)) ((x,y),z) ((x',y),z')


end Change

end Holant.Pauli

