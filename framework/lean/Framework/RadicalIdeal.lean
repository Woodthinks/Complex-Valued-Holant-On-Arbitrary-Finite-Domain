import Framework.BilinearCut

/-! Equality against all opposite tests is preserved under renaming, linear combinations and partial gluing on either side. In particular the negligible subspaces form a tensor ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed
open Spaces

variable {D A B C : Type} [Fintype D] [DecidableEq D] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
variable {F : Alphabet D}

theorem Seen.add {f g x y : Table D A} (a : Seen F f g) (b : Seen F x y) :
    Seen F (f+x) (g+y) := by
  intro z k
  simpa only [test,Pi.add_apply,add_mul,Finset.sum_add_distrib] using
    congrArg₂ (· + ·) (a z k) (b z k)

theorem Seen.smul {f g : Table D A} (a : Seen F f g) (c : ℂ) :
    Seen F (c • f) (c • g) := by
  intro z k
  simpa only [test,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] using
    congrArg (c * ·) (a z k)

omit [DecidableEq D] in
theorem shift (e : A ≃ B) (f : Table D A) (z : Table D B) :
    test (fun x => f (x ∘ e)) z=test f (fun y => z (y ∘ e.symm)) := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl D))
  intro x
  change _=f (x ∘ e) * z ((x ∘ e) ∘ e.symm)
  rw [Function.comp_assoc,Equiv.self_comp_symm]
  rfl

theorem Seen.relabel {f g : Table D A} (a : Seen F f g) (e : A ≃ B) :
    Seen F (fun x => f (x ∘ e)) (fun x => g (x ∘ e)) := by
  intro z k
  rw [shift,shift,a _ (change k e.symm)]

theorem Seen.parallel {f g : Table D (A ⊕ B)} {x y : Table D (A ⊕ C)}
    (a : Seen F f g) (b : Seen F x y) (k : g ∈ on F _) (s : x ∈ on F _) :
    Seen F (pair f x) (pair g y) := by
  intro z h
  have i : turn x ∈ on F _ := change s _
  have j : turn z ∈ on F _ := change h _
  have l : turn g ∈ on F _ := change k _
  rw [cut_left,a _ (paired i j),← cut_left,cut_right g x,b _ (paired l h),← cut_right]

theorem scalar {f g : Table D Empty} (a : Seen F f g) : f=g := by
  have t := a 1 (empty F Empty)
  simp only [test,Fintype.sum_unique,Pi.one_apply,mul_one] at t
  funext z
  rw [Subsingleton.elim z default]
  exact t

end Holant.Framework.Observed
