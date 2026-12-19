import Holant.ChannelFlagSurveyReduction
import Holant.ChannelFlagSignedReduction

/-! Projective paths of the reduced survey lift to the original survey. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace Holant.Channel.Filtration.Physical.Surveys
open Controlled Descent Link.Form
open scoped Classical
variable {k C W D : Type} {I : W → Type} [Field k]
    [Fintype D] [DecidableEq D] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {pin : (Σ u,I u) ≃ C × Bool} {F : C → Format D}
    {v : Place k} {f d : Input v.A D I}

variable (S : Surveys pin F (complexify v f) (complexify v d))
  (g : Reduced (v := v) (f := f) (d := d) S)

omit [Fintype D] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem keeps : Link.Retains v.A.subtype v.reduce
    (Occurs (combined pin F S)) (Seeds (combined pin F S))
    (Occurs (combined pin F (take S g))) (Seeds (combined pin F (take S g))) := by
  constructor
  · intro i j a b B hb
    cases hb with
    | pair t r => exact ⟨_,Occurs.pair (A := combined pin F S) t r,(g t.1 t.2).paths r⟩
  · intro i j a b A ha
    cases ha with
    | pair t r => exact ⟨_,Occurs.pair (A := combined pin F (take S g)) t r⟩
  · rintro _ ⟨t,r,rfl⟩
    exact ⟨t,r,rfl⟩

omit [Fintype D] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem budget {n : ℕ} (hn : Budget (combined pin F S) n) :
    Budget (combined pin F (take S g)) n := by
  have e := keeps S g
  rcases hn with ⟨⟨s,hs⟩,h⟩|h
  · exact .inl ⟨⟨s,e.oriented hs⟩,e.unbound_lifts.limited (fun _ _ eq => Subtype.ext eq) h⟩
  exact .inr (e.signed (fun _ _ eq => Subtype.ext eq) h)

end Holant.Channel.Filtration.Physical.Surveys
