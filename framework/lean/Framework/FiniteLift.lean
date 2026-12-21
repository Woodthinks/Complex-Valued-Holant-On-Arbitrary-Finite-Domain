import Framework.SpecialLift

/-! Finiteness passes to the full determinant-one lift. A finite transpose-closed monoid of lifts is a group, with all scalar roots of unity retained. -/
set_option autoImplicit false
set_option maxHeartbeats 944000
noncomputable section
namespace Holant.Framework.Lifts
open Matrix Structure

variable {D : Type} [Fintype D] [DecidableEq D] (S : Systems.Projective D)

def lift : Submonoid (SL D) := S.val.comap Matrix.SpecialLinearGroup.coeMonoidHom

theorem contains (A : SL D) : A ∈ lift S ↔ A.val ∈ S.val := Iff.rfl

theorem transpose (A : SL D) (k : A ∈ lift S) : A.transpose ∈ lift S :=
  S.property.1 _ k

theorem central : Subgroup.center (SL D) ≤ (show Set (SL D) from ↑(lift S)) := by
  intro A a
  obtain ⟨c,_,e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp a
  change A.val ∈ S.val
  rw [← e,← S.property.2]
  exact ⟨1,S.val.one_mem,c,by rw [Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]⟩

variable [Nonempty D]

theorem all_directions :
    (fun A : SL D => scalarOrbit A.val) '' (lift S : Set (SL D))=Rows.directions S.val := by
  ext T
  constructor
  · rintro ⟨A,a,rfl⟩
    exact ⟨A.val,⟨a,unit _⟩,rfl⟩
  rintro ⟨M,⟨m,u⟩,rfl⟩
  obtain ⟨A,a⟩ := normalize M u
  refine ⟨A,?_,a.symm⟩
  obtain ⟨c,_,t⟩ := scalarOrbit_eq_iff.mp a
  change A.val ∈ S.val
  rw [← S.property.2]
  exact ⟨_,m,c,t.symm⟩

theorem finite (p : (Rows.directions S.val).Finite) : (lift S : Set (SL D)).Finite := by
  rw [← all_directions S] at p
  apply Set.Finite.of_finite_fibers _ p
  rintro _ ⟨A,_,rfl⟩
  classical
  apply Set.Finite.of_finite_image (f := fun B : SL D => B.val) _ (fun _ _ _ _ e => Subtype.ext e)
  let k := Polynomial.nthRoots (Fintype.card D) (1:ℂ)
  apply (k.toFinset.finite_toSet.image (fun c : ℂ => c • A.val)).subset
  rintro _ ⟨B,⟨_,e⟩,rfl⟩
  obtain ⟨c,h,a⟩ := (fibre A B).mp (Eq.symm e)
  exact ⟨c,Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots Fintype.card_pos).mpr h),a⟩

def group (p : (Rows.directions S.val).Finite) : Subgroup (SL D) where
  __ := lift S
  inv_mem' := by
    intro A m
    let _ : Finite (lift S) := (finite S p).to_subtype
    let v : ℕ → lift S := fun i => ⟨A^i,(lift S).pow_mem m _⟩
    have k (i j : ℕ) (h : i<j) (e : v i=v j) : A⁻¹ ∈ lift S := by
      let n := j-(i+1)
      have t : A^i=A^j := congrArg Subtype.val e
      have r : A*A^n=1 := mul_left_cancel (a := A^i) (by
        rw [mul_one,← pow_succ',← pow_add,show i+(n+1)=j by omega,t])
      rw [inv_eq_of_mul_eq_one_right r]
      exact (lift S).pow_mem m n
    obtain ⟨i,j,n,t⟩ := Finite.exists_ne_map_eq_of_infinite v
    exact (lt_or_gt_of_ne n).elim (fun h => k i j h t) (fun h => k j i h t.symm)

end Holant.Framework.Lifts
