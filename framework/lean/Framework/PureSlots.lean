import Framework.SlidingAlternatives

/-! For a sliding idempotent the action at one site equals simultaneous projection at every site. Complementary projections resolve every positive-arity tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 1160000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix PortSpan Incidence Structure
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
variable (f : Tensor D n)
variable {P : Matrix D D ℂ}

theorem propagate (p : IsIdempotentElem P) (h : Slides P f) (i : Fin n)
    (s : Finset (Fin n)) :
    localize (act f i P) (fun j => if j ∈ s then P else 1)=act f i P := by
  induction s using Finset.induction_on with
  | empty => simpa using unchanged (act f i P)
  | @insert j l t u =>
    have b : act (act f i P) j P=act f i P := by rw [h.site i j,sequential,p.eq]
    have e := congrArg (fun g => act g j P) u
    rw [b,act,composite] at e
    refine Eq.trans ?_ e
    congr 1
    funext a
    by_cases w : a=j
    · subst a;simp [atSite,t]
    simp [atSite,w]

theorem pure (p : IsIdempotentElem P) (h : Slides P f) (i : Fin n) :
    localize f (fun _ => P)=act f i P := by
  have t := propagate f p h i Finset.univ
  simp only [Finset.mem_univ,ite_true,act,composite] at t
  refine Eq.trans ?_ t
  congr 1
  funext j
  by_cases e : j=i
  · subst j; simp [atSite,p.eq]
  simp [atSite,e]

theorem split_slots (p : IsIdempotentElem P) (h : Slides P f) (k : Slides (1-P) f)
    (t : 0<n) : f=localize f (fun _ => P)+localize f (fun _ => 1-P) := by
  let i : Fin n := ⟨0,t⟩
  rw [pure f p h i,pure f p.one_sub k i,← linear,add_sub_cancel,identity]

theorem any_arity (h : 2≤n → Slides P f) : Slides P f := by
  by_cases a : 2 ≤ n
  · exact h a
  intro i j
  have : i=j := Fin.ext (by omega)
  rw [this]

end Holant.Framework.Sliding
