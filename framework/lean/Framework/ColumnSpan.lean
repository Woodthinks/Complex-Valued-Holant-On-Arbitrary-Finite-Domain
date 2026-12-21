import Framework.OnePortMaps
import Framework.BundleBridge

/-! Every port of every label belongs to one common space. A projection fixing that space fixes the entire tensor even when different positions are highly correlated. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace Holant.Framework.PortSpan
open Incidence Matrix Structure Bond

variable {D L I : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {r : I → ℕ} (f : (i : I) → Tensor D (r i))

def columns := Submodule.span ℂ {x | ∃ i j y, x=slice (f i) j y}

omit [Fintype D] [DecidableEq D] in
theorem member (i : I) (j : Fin (r i)) (y : Fin (r i) → D) :
    slice (f i) j y ∈ columns f := Submodule.subset_span ⟨i,j,y,rfl⟩

theorem fixed {M : Matrix D D ℂ} (h : ∀ x ∈ columns f, M *ᵥ x=x)
    (i : I) (s : Finset (Fin (r i))) :
    localize (f i) (fun j => if j ∈ s then Mᵀ else 1)=f i := by
  induction s using Finset.induction_on with
  | empty => simpa using unchanged (f i)
  | @insert j t a u =>
    have p : localize (f i) (atSite j Mᵀ)=f i := by
      funext y
      rw [one_site,h _ (member f i j y),update_column]
    have v := congrArg (fun g => localize g (atSite j Mᵀ)) u
    rw [composite,p] at v
    refine Eq.trans ?_ v
    apply congrArg (localize (f i))
    funext l
    by_cases b : l=j
    · subst l; simp [a,atSite]
    simp [atSite,b]

theorem normalize {M : Matrix D D ℂ} (h : ∀ x ∈ columns f, M *ᵥ x=x) :
    change f Mᵀ=f := by
  funext i
  have t := fixed f h i Finset.univ
  simp only [Finset.mem_univ,ite_true] at t
  exact t

omit [DecidableEq L] in
theorem supported (X : Matrix D L ℂ) (P : Matrix L D ℂ)
    (h : ∀ x ∈ columns f, X *ᵥ (P *ᵥ x)=x) :
    change (change f Pᵀ) Xᵀ=f := by
  rw [BundledEdges.twice,← Matrix.transpose_mul]
  exact normalize f (fun x k => by rw [← Matrix.mulVec_mulVec,h x k])

end Holant.Framework.PortSpan
