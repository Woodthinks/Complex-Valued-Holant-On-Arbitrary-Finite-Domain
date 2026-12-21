import Framework.SimultaneousGluing

/-! Reordering and partial gluing descend to the quotient independently of representatives. The canonical boundary isomorphisms preserve both operations on every class. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Observed.Model
open Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D L A B C : Type}
variable [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
variable (M : Model r D)

def representative (x : M.Q A) : on M.labels A :=
  Classical.choose (Submodule.mkQ_surjective (LinearMap.ker (Letters.probe M.labels A)) x)

theorem exact (x : M.Q A) : view M.labels (M.representative x)=x :=
  Classical.choose_spec (Submodule.mkQ_surjective (LinearMap.ker (Letters.probe M.labels A)) x)

def permute (e : A ≃ B) (x : M.Q A) : M.Q B :=
  view M.labels ⟨_,change (M.representative x).property e⟩

def glue (x : M.Q (A ⊕ B)) (y : M.Q (A ⊕ C)) : M.Q (B ⊕ C) :=
  view M.labels ⟨_,paired (M.representative x).property (M.representative y).property⟩

theorem permute_view (e : A ≃ B) (x : on M.labels A) :
    M.permute e (view M.labels x)=view M.labels ⟨_,change x.property e⟩ := by
  rw [permute,eq_iff]
  exact Seen.relabel ((eq_iff _ _ _).mp (M.exact _)) e

theorem glue_view (x : on M.labels (A ⊕ B)) (y : on M.labels (A ⊕ C)) :
    M.glue (view M.labels x) (view M.labels y)=
      view M.labels ⟨_,paired x.property y.property⟩ := by
  rw [glue,eq_iff]
  exact Seen.parallel ((eq_iff _ _ _).mp (M.exact _)) ((eq_iff _ _ _).mp (M.exact _))
    x.property (M.representative _).property

variable (N : Model r L) (h : M.Agrees N)

theorem exchange_permute (e : A ≃ B) (x : M.Q A) :
    M.exchange N h B (M.permute e x)=N.permute e (M.exchange N h A x) := by
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y,t⟩ := M.partner N x
  change M.exchange N h B (M.permute e (view M.labels x))=N.permute e (M.exchange N h A (view M.labels x))
  rw [M.permute_view,transported M N h x y t,N.permute_view]
  exact M.transported N h _ _ (t.permute e)

theorem exchange_glue (x : M.Q (A ⊕ B)) (y : M.Q (A ⊕ C)) :
    M.exchange N h (B ⊕ C) (M.glue x y)=
      N.glue (M.exchange N h _ x) (M.exchange N h _ y) := by
  generalize a : M.exchange N h (A ⊕ B) x=x'
  generalize b : M.exchange N h (A ⊕ C) y=y'
  obtain ⟨u,t⟩ := M.partner N (M.representative x)
  obtain ⟨v,k⟩ := M.partner N (M.representative y)
  have d := M.transported N h _ u t
  have z := M.transported N h _ v k
  rw [M.exact,a] at d
  rw [M.exact,b] at z
  rw [d,z,N.glue_view,glue]
  exact M.transported N h _ _ (t.join k)

end Holant.Framework.Observed.Model
