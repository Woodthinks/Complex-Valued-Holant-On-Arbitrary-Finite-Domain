import Framework.ConnectionSpace

/-! Each quotient class is a linear combination of the images of ordinary diagrams. This yields an induction principle on the quotient and uniqueness on the generating list. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed.Model
open Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D A : Type}
variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] (M : Model r D)

theorem induction (p : M.Q A → Prop)
    (atom : ∀ G : Pattern r A, p (M.state G)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ c : ℂ, ∀ x, p x → p (c • x)) (x : M.Q A) : p x := by
  obtain ⟨⟨y,h⟩,rfl⟩ := Submodule.mkQ_surjective _ x
  induction h using Submodule.span_induction with
  | mem _ t =>
    obtain ⟨G,rfl⟩ := t
    obtain ⟨H,rfl⟩ := M.mark.surjective G
    exact atom H
  | zero =>
    change p ((LinearMap.ker (Letters.probe M.labels A)).mkQ 0)
    rwa [map_zero]
  | add y z hy hz u v =>
    change p ((LinearMap.ker (Letters.probe M.labels A)).mkQ (⟨y,hy⟩+⟨z,hz⟩))
    rw [map_add]; exact add _ _ u v
  | smul c y hy u =>
    change p ((LinearMap.ker (Letters.probe M.labels A)).mkQ (c • ⟨y,hy⟩))
    rw [map_smul]; exact smul _ _ u

theorem spans :
    Submodule.span ℂ (Set.range (M.state (A := A)))=⊤ := by
  let s := Submodule.span ℂ (Set.range (M.state (A := A)))
  exact top_unique (fun x _ => M.induction (· ∈ s)
    (fun G => Submodule.subset_span ⟨G,rfl⟩) s.zero_mem
    (fun _ _ => s.add_mem) (fun c _ => s.smul_mem c) x)

theorem ext {U : Type} [AddCommGroup U] [Module ℂ U]
    (a b : M.Q A →ₗ[ℂ] U) (h : ∀ G, a (M.state G)=b (M.state G)) : a=b := by
  apply LinearMap.ext
  exact M.induction (fun x => a x=b x) h (by simp)
    (fun _ _ k t => by rw [map_add,map_add,k,t]) (fun _ _ k => by rw [map_smul,map_smul,k])

theorem rank : Module.finrank ℂ (M.Q A) ≤ Fintype.card D ^ Fintype.card A := by
  have h := Submodule.finrank_quotient_le (LinearMap.ker (Letters.probe M.labels A))
  refine h.trans ((on M.labels A).finrank_le.trans ?_)
  rw [Module.finrank_pi,Fintype.card_fun]

end Holant.Framework.Observed.Model
