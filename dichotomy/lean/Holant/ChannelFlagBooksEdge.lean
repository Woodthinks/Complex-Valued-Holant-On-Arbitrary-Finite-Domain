import Holant.ChannelFlagBooksChoices

/-! Additional paired phases are constant on a whole classical sector of
an incidence. Their absolute values are one. No place has been chosen yet. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)

namespace Plan


structure LabelPhase (W : N.Selection) (pin : (Σ s,I s) ≃ C × Bool) where
  val : ∀ c,(W.item (headAt pin c)).J → ℂ
  norm : ∀ c j,star (val c j) * val c j = 1

variable {P : Plan pin A F} (e : LabelPhase W pin)
variable (B : P.Viewed) (v : V) (a : W.LabelsAt v)


namespace Viewed

def label (q : Σ s,I s) (j : (W.item q).J) : ℂ :=
  Profile.readSide (pin q).2 (e.val (pin q).1 ((B.rename q).block j))

def factor : ℂ := ∏ i,B.label e ⟨v,i⟩ (a i)

theorem label_phase (q : Σ s,I s) (j : (W.item q).J) :
    star (B.label e q j) * B.label e q j = 1 := by
  rw [label,Profile.readSide]
  split
  · rw [star_star,mul_comm]
    exact e.norm _ _
  exact e.norm _ _

theorem factor_phase : star (B.factor e v a) * B.factor e v a = 1 := by
  rw [factor,star_prod,← prod_mul_distrib]
  exact prod_eq_one (fun _ _ => B.label_phase e _ _)

theorem factor_ne : B.factor e v a ≠ 0 :=
  right_ne_zero_of_mul ((B.factor_phase e v a).trans_ne one_ne_zero)

theorem label_pin {q : Σ s,I s} {c : C} {b : Bool} (h : pin q = (c,b))
    {j : (W.item q).J} {l : (W.item (headAt pin c)).J} (he : HEq l j) :
    B.label e q j = Profile.readSide b (e.val c l) := by
  have hc : (pin q).1 = c := congrArg Prod.fst h
  have hb : (pin q).2 = b := congrArg Prod.snd h
  subst c b
  have hm : (B.rename q).block j = l :=
    eq_of_heq (((B.rename q).on_block j).trans he.symm)
  exact congrArg (fun t => Profile.readSide (pin q).2 (e.val (pin q).1 t)) hm

theorem label_head (c : C) (j : (W.item (headAt pin c)).J) :
    B.label e (headAt pin c) j = e.val c j :=
  B.label_pin e (pin.apply_symm_apply (c,false)) HEq.rfl

theorem label_tail (c : C) (j : (W.item (pin.symm (c,true))).J)
    (l : (W.item (headAt pin c)).J) (h : HEq l j) :
    B.label e (pin.symm (c,true)) j = star (e.val c l) :=
  B.label_pin e (pin.apply_symm_apply (c,true)) h

end Viewed

variable (P)

def sectorPhase (c : C) (d : D) : ℂ :=
  if h : ∃ x,P.loc c x = d then e.val c h.choose.1 else 1

theorem at_sector (c : C) (x : (W.item (headAt pin c)).Index) :
    P.sectorPhase e c (P.loc c x) = e.val c x.1 := by
  have h : ∃ y,P.loc c y = P.loc c x := ⟨x,rfl⟩
  rw [sectorPhase,dite_eq_left h,(P.loc c).injective h.choose_spec]

theorem sector_phase (c : C) (d : D) :
    star (P.sectorPhase e c d) * P.sectorPhase e c d = 1 := by
  rw [sectorPhase]
  split
  · exact e.norm _ _
  simp

end Plan
end Holant.Pauli.Sites.Selection
