import Holant.ChannelFlagScanSpot
import Holant.ChannelFlagScanSystem
import Holant.ClassicalReplica

/-!
# A family of local replay contexts indexed by sheets

One color per incidence separates the two ends of a loop. Agreement
across an edge uses the change of sheets on that edge.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Cook.Directed Bundle Holant.Pauli Holant.Descent
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (W : C → View K D) (P : Placement C D X) (Q : Placement C D Y)


theorem View.dual_pair (G : View K X) (H : View K Y) :
    (G.pair H).dual = G.dual.pair H.dual := by
  apply View.ext
  · exact fun _ _ => rfl
  intro i
  change -(G.w i.1 + H.w i.2) = -G.w i.1 + -H.w i.2
  exact neg_add _ _

variable {Γ : Type} (v : Place K) (A : Γ → C → View K D)

def audience : Replay.Audience C D where
  ctx _ := Set.range fun t => system (A t) v

abbrev position (D : Type) (c : C) := Many.spot D (c,false)

theorem system_iff {M : Op ℂ X} : (system W v).Has P M ↔ At v (induced W P) M :=
  has_iff W P v

theorem single_iff (c : C) (M : Op ℂ D) :
    (audience v A).single (position D c) M ↔ ∀ t, At v (A t c) M := by
  have h (t : Γ) : (system (A t) v).Has (position D c) M ↔ At v (A t c) M := by
    rw [system_iff,position,induced_spot]
  constructor
  · exact fun s t => (h t).mp (s _ ⟨t,rfl⟩)
  rintro f _ ⟨t,rfl⟩
  exact (h t).mpr (f t)

theorem double_iff (c : C) (M : Op ℂ (D × D)) :
    (audience v A).double (position D c) M ↔ ∀ t, At v ((A t c).pair (A t c)) M := by
  have h (t : Γ) : (system (A t) v).Has ((position D c).pair (position D c)) M ↔
      At v ((A t c).pair (A t c)) M := by
    rw [system_iff,induced_pair,position,induced_spot]
  constructor
  · exact fun s t => (h t).mp (s _ ⟨t,rfl⟩)
  rintro f _ ⟨t,rfl⟩
  exact (h t).mpr (f t)

theorem dualAt {a b : C} (h : ∀ t, ∃ s, A t b = (A s a).dual) :
    (audience v A).DualAt (position D a) (position D b) (Equiv.refl D) := by
  constructor
  · intro M e
    rw [single_iff] at e ⊢
    intro t
    obtain ⟨s,h'⟩ := h t
    rw [h']
    exact (e s).dual
  intro M e
  rw [double_iff] at e ⊢
  intro t
  obtain ⟨s,h'⟩ := h t
  rw [h',← View.dual_pair]
  exact (e s).dual

theorem localAt {I : Type} {B : I → Type} (R : ∀ i, Placement C D (B i))
    {usable : Replay.System C D → Prop} (h : ∀ t, usable (system (A t) v)) :
    (audience v A).localAt R usable := by
  rintro i _ ⟨t,rfl⟩
  exact ⟨_,h t,⟨fun _ => id,fun _ => id⟩,fun _ =>
    ⟨_,⟨t,rfl⟩,⟨fun _ => id,fun _ => id⟩⟩⟩


end ReplayOp
end Holant.Channel.Filtration