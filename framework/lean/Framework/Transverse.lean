import Framework.TraceCuts
import Framework.Atoms

/-! A transversal split of the vectorized marginal forces a pure cut
of the original tensor. Hermiticity and two Gram inequalities suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework.Ports
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D]

def flip (x : A × Bool → D) := fun p : A × Bool => x (p.1,!p.2)

omit [Fintype A] [Fintype D] [DecidableEq A] in
theorem flip_flip (x : A × Bool → D) : flip (flip x) = x := by
  funext ⟨i,b⟩; cases b <;> rfl

theorem hermitian (f : Table A D) (s : Finset A) (x : A × Bool → D) :
    conj (marginal f s x) = marginal f s (flip x) := by
  unfold marginal red
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul,Complex.conj_conj,mul_comm]
  rfl

def mirror (a : Finset (A × Bool)) := a.image (fun p => (p.1,!p.2))

omit [Fintype A] [Fintype D] in
theorem flip_paste (a : Finset (A × Bool)) (x y : A × Bool → D) :
    flip (paste a (flip x) (flip y)) = paste (mirror a) x y := by
  have e (i : A) (b : Bool) : (i,b) ∈ mirror a ↔ (i,!b) ∈ a := by
    rw [mirror,Finset.mem_image]
    constructor
    · rintro ⟨⟨j,c⟩,h,k⟩
      cases b <;> cases c <;> simp_all
    · intro h; exact ⟨(i,!b),h,by simp⟩
  funext ⟨i,b⟩
  simp [paste,flip,e]

variable {f : Table A D} {s : Finset A} {a : Finset (A × Bool)}

theorem mirrored (h : Sep (marginal f s) a) : Sep (marginal f s) (mirror a) := by
  intro x y
  have e := congrArg (starRingEnd ℂ) (h (flip x) (flip y))
  simpa only [map_mul,hermitian,flip_flip,flip_paste] using e

omit [Fintype A] in
theorem together (a : Finset (A × Bool)) : a ∪ mirror a = both (a.image Prod.fst) := by
  ext ⟨i,b⟩
  rw [Finset.mem_union,mem_both,mirror,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro (h|⟨p,h,hp⟩)
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,by injection hp⟩
  · rintro ⟨⟨j,c⟩,h,hj⟩
    change j=i at hj; subst j
    by_cases e : b=c
    · exact Or.inl (e.symm ▸ h)
    · exact Or.inr ⟨(i,c),h,by cases c <;> cases b <;> simp_all⟩

theorem followed (h : Sep (marginal f s) a) :
    Sep (marginal f s) (both (a.image Prod.fst)) := by
  rw [← together]
  exact h.union (mirrored h)

theorem transverse (h : Sep (marginal f s) a)
    (oriented : ∀ i ∈ s, (i,true) ∈ a ↔ (i,false) ∉ a) : Sep f s := by
  let B := Finset.univ.filter (fun i : A => (i,false) ∈ a)
  have same (x y : A → D) :
      marginal f s (paste a (pair x y) (pair y x)) =
      red f s (paste B x y) (paste B x y) := by
    rw [← marginal_pair]
    apply marginal_on
    rintro ⟨i,b⟩ e
    have hi := mem_both.mp e
    cases b <;> simp [pair,paste,B,oriented i hi]
  have eq (x y : A → D) :
      red f s x y * red f s y x =
        red f s (paste B x y) (paste B x y) * red f s (paste B y x) (paste B y x) := by
    simpa only [same,marginal_pair] using h (pair x y) (pair y x)
  have twice (x y : A → D) : paste B (paste B x y) (paste B y x) = x := by
    funext i; by_cases hi : i ∈ B <;> simp [paste,hi]
  apply (sep_iff _ _).mpr
  intro x y
  have k := positive f s (paste B x y) (paste B y x)
  apply le_antisymm _ (positive _ _ _ _)
  unfold defect at *
  rw [eq,twice,twice] at k
  rw [eq]
  linarith

end Holant.Framework.Ports
