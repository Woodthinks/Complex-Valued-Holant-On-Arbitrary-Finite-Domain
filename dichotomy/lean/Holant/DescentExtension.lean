import Holant.DescentUnit
import Holant.ChannelFlagSmithPlace

/-! A complex valuation extending the chosen finite-field specialization. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

open IsLocalRing Channel.Filtration
variable {A : Type} [CommRing A]

theorem prolong (f : A →+* ℂ) (h : Function.Injective f) (ρ : A →+* k)
    (p : ℕ) [CharP k p] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (v : Place L) (b : A →+* v.A),
      v.A.subtype.comp b = f ∧ v.reduce.comp b = j.comp ρ := by
  have hk : RingHom.ker f ≤ RingHom.ker ρ := by
    rw [(RingHom.injective_iff_ker_eq_bot f).mp h]
    exact bot_le
  obtain ⟨V,u,hu,he⟩ := Extension.dominate _ _ hk
  obtain ⟨R,t,r,b,hb⟩ := Extension.coincidence _ _ he
  let L := AlgebraicClosure R
  let q := algebraMap R L
  let j := q.comp b
  let v : Place L := ⟨V,q.comp (r.comp (residue V)),fun a ha => by
    rw [RingHom.comp_apply,RingHom.comp_apply,(residue_eq_zero_iff _).mpr ha,
      map_zero,map_zero]⟩
  have : CharP L p := ⟨fun n => by
    rw [← map_natCast j,← map_zero j,j.injective.eq_iff,CharP.cast_eq_zero_iff k p]⟩
  exact ⟨L,inferInstance,inferInstance,inferInstance,j,v,u,RingHom.ext hu,
    RingHom.ext fun a => congrArg q (hb a)⟩

end Holant.Descent
