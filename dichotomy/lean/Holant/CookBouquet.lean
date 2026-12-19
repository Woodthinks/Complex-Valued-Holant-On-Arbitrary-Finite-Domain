import Holant.CookScore
import Holant.CookSheetIndex
import Holant.CoverQuery
import Holant.MachineNatural

/-!
# Unconditional oracle hardness for the bouquet example

The reduction sends every verifier input to one explicitly numbered
permutation cover, reads the zeroth coordinate of its partition function,
and extracts a bounded binary window. It works for every completion of
the restriction oracle. The transfer statement only needs equality of
the closed values on these covers.
-/

set_option autoImplicit false
noncomputable section
namespace Holant
open Oracle Holant.Directed

namespace Cook.Sheets
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable (G : Gadget F)

theorem solve (h : ∀ t, Holant.partition (G.expand (instanceCover t)) =
      (instanceCover t).value Bouquet.T)
    {X : Type} {enc : X → Word} {t : X → Task}
    (e : Explicit true (Matches (onCover G) (CoverFamily.answers G)) enc t) :
    Builds true (Matches (onCover G) (CoverFamily.answers G)) enc
      (fun x => (t x).eval.bits) := by
  have p := CoverFamily.query G (programmable e)
  have result := p.natural (n := fun x => packed (gap (t x)) (score (t x)))
    (fun x => (h (t x)).trans (cover_value (t x)))
  have d := buildGap e
  exact (result.bits_window (d.mul e.request) d).congr (fun x => congrArg Nat.bits (extract (t x)))

theorem hard_restriction (h : ∀ t, Holant.partition (G.expand (instanceCover t)) =
      (instanceCover t).value Bouquet.T) : HardRestriction G := by
  obtain ⟨A,hA⟩ := Encoding.valid F
  exact Task.hard_of_program (answer := CoverFamily.answers G)
    ⟨A,fun c => hA (G.expand c)⟩ (fun v => solve G h (Tableau.explicit v))

theorem hard_of_values (h : ∀ c : Cover, c.value G.eval = c.value Bouquet.T) :
    HardRestriction G :=
  hard_restriction G fun _ => (G.partition_expand _).trans (h _)

end Cook.Sheets

namespace Bouquet
variable {F : Alphabet Bool} (G : Gadget F)

theorem restriction_of_orbit (h : T ∈ closure (Gauge.orbit G.eval)) :
    HardRestriction G :=
  Cook.Sheets.hard_restriction G (fun _ => cover_eval G h _)

theorem reductions_of_orbit (h : T ∈ closure (Gauge.orbit G.eval)) :
    ProofData.ReductionsAt G T := by
  intro v
  have e := funext (ProofData.orbit_target G T h)
  rw [e]
  exact (restriction_of_orbit G h).2 _ ⟨v,fun _ => rfl⟩

theorem hard_gadget : ∃ G : Gadget language, ¬PassesBase G.eval ∧ HardRestriction G := by
  obtain ⟨G,e⟩ := realized
  exact ⟨G,by rw [e]; exact fails_base,
    Cook.Sheets.hard_of_values G (fun c => by rw [e])⟩

theorem difficult : Difficult language := by
  obtain ⟨_,_,h⟩ := hard_gadget
  exact restriction_hard h

theorem dichotomy : DichotomyFor language :=
  ⟨fun h => (language_fails h).elim,fun _ => ⟨difficult,hard_gadget⟩⟩

end Bouquet
end Holant
