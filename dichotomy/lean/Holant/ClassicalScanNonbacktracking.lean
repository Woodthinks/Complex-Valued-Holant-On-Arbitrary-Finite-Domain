import Holant.ClassicalScanAt
import Holant.ClassicalTravel
import Holant.ClassicalLiftSimple

/-! Saturation at a physical incidence makes every internal marginal
faithful. A nontrivial pure pair therefore crosses between distinct
incidences, so following the pair and then the wire never immediately
reverses the incoming physical wire. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Change
open scoped Classical MatrixOrder ComplexOrder

namespace Change

theorem reduced_posDef_of_subset {I X Y : Type} [Fintype I] [DecidableEq I]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [Fintype X] [Fintype Y] {s t : Finset I} {f : Config D → ℂ}
    (A : Bundle D s X) (B : Bundle D t Y) (h : s ⊆ t) (hp : (reduced f B).PosDef) :
    (reduced f A).PosDef := by
  let R := Bundle.view D (t \ s)
  have hd : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have he : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset h).symm
  rw [← reduced_left f A R hd he]
  exact Filtration.Positive.positive_left (reduced_posDef f B (A.pair R hd he) hp)

end Change

namespace Slot.Array

open Filtration.Positive

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) (a : Config J) (t : H)

def incidenceSlots : Finset (Positions L) := Finset.univ.filter (fun i => i.1 = t)

def incidenceBundle : Bundle (Row L a) (incidenceSlots L t) (Grouped L a t) where
  read x := (divide L a t x).1
  onto y := ⟨(divide L a t).symm (y,Classical.arbitrary _),
    congrArg Prod.fst ((divide L a t).apply_symm_apply _)⟩
  eq x y := by
    change group L a x t = group L a y t ↔ _
    simp only [incidenceSlots,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun h i hi => ?_,fun h => funext fun j => h ⟨t,j⟩ rfl⟩
    obtain ⟨u,j⟩ := i
    change u = t at hi
    subst u
    exact congrFun h j

def incidenceRest : Bundle (Row L a) (incidenceSlots L t)ᶜ (Slot.rest (Grouped L a) t) where
  read x := (divide L a t x).2
  onto y := ⟨(divide L a t).symm (Classical.arbitrary _,y),
    congrArg Prod.snd ((divide L a t).apply_symm_apply _)⟩
  eq x y := by
    change (Bundle.view (Grouped L a) {t}ᶜ).read (group L a x) =
      (Bundle.view (Grouped L a) {t}ᶜ).read (group L a y) ↔ _
    rw [Bundle.eq]
    simp only [incidenceSlots,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_singleton]
    exact ⟨fun h i hi => congrFun (h i.1 hi) i.2,fun h u hu => funext fun j => h ⟨u,j⟩ hu⟩

omit [∀ t, Fintype (J t)] in
theorem reduced_incidence (f : Config B → ℂ) :
    reduced (localKet L f a) (incidenceBundle L a t) =
      reduced (groupedKet L f a) (Bundle.one (Grouped L a) t) := by
  let G := incidenceBundle L a t
  let R := incidenceRest L a t
  let A := Bundle.one (Grouped L a) t
  let Q := Bundle.view (Grouped L a) {t}ᶜ
  have hs : G.split R rfl = (group L a).trans (A.split Q rfl) := by
    ext x <;> rfl
  ext x y
  rw [reduced_entry _ G R rfl,reduced_entry _ A Q rfl,hs]
  exact Finset.sum_congr rfl fun z _ => by
    rw [local_eq,local_eq]
    simp only [Equiv.symm_trans_apply,Equiv.apply_symm_apply]

variable [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)]

omit [∀ t, Fintype (J t)] in
theorem Saturated.bond_crosses {f : Config B → ℂ}
    {c : ℂ} {i j : Positions L} (h : Saturated E f i.1)
    (hr : Ready (c • localKet L f a)) (hb : hr.Bond i j) : i.1 ≠ j.1 := by
  intro e
  have hf : localKet L f a ≠ 0 := fun hz => ready_live hr (by rw [hz,smul_zero])
  have hc : c ≠ 0 := fun hz => ready_live hr (by rw [hz,zero_smul])
  have hp := h.full L i.1 a hf
  rw [← reduced_incidence L a i.1 f] at hp
  have ht : (reduced (c • localKet L f a) (incidenceBundle L a i.1)).PosDef := by
    rw [reduced_scale]
    exact hp.smul (scaled hc)
  let Q := (Bundle.one (Row L a) i).add j (by simpa using hb.2.1)
  have hs : ({j,i} : Finset (Positions L)) ⊆ incidenceSlots L i.1 := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [incidenceSlots,e.symm]
  have hrank := hb.2.2
  rw [hr.pos Q,Matrix.rank_of_isUnit _ (reduced_posDef_of_subset Q _ hs ht).isUnit,
    Fintype.card_prod] at hrank
  exact (hb.1.trans_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)).ne hrank.symm

end Slot.Array

namespace Sites.Selection

open Cook.Directed

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem Wire.opposite_port (h : W.Wire x y M) : y.1 = N.σ x.1 := by
  cases h with
  | forward => rfl
  | backward q => exact (N.invol q.val).symm

variable [∀ p, DecidableEq (B p)] {f : ∀ v, Config (Local I B v) → ℂ}

theorem Leap.nonbacktracking (h : W.Leap f x y M) (hf : W.FullAt f) :
    y.1 ≠ N.σ x.1 := by
  cases h with
  | pair v a c hr i j hb Q u =>
    intro he
    have hs := N.σ.injective (u.opposite_port.symm.trans he)
    exact Slot.Array.Saturated.bond_crosses (W.grids v) a (hf v i.1) hr hb
      (eq_of_heq (Sigma.mk.inj hs.symm).2)

end Sites.Selection

end Holant.Pauli
