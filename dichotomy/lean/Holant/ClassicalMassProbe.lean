import Holant.ClassicalMassFamily
import Holant.ClassicalArrayReplay

/-!
# Replay of the input and each physical marginal

The local context supplies a rank-one density and accepts a finite
list of scalar units. All projections, retained tests and witnesses
of matched structure are then available in this same context.
-/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Slot Slot.Array Replay Filtration.Spectra


variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} (L : ∀ i, Grid (E i))
  {f : Config B → ℂ} {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)} {R : ∀ i, Placement α D (B i)}
  {K : ∀ i, Op (B i)} {A : Audience α D} {Z : Set ℂ} {n : ℕ}

variable (H : Physical S) (hf : Available P S f)
    (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
    (hg : ∀ t s, ((P t).pair (P t)).Allows S ((L t).gate s))


variable [∀ i, DecidableEq (J i)]
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : Supports A R E f)
    (hl : ∀ t, In Z (reduced f (Change.Bundle.one B t)))
    (hx : ∀ t, Fintype.card (B t) ≤ n)
    (hk : Fintype.card I ≤ n) (hy : Fintype.card (Config B) ≤ n)
    (hw : Fintype.card (Config B × Config B) ≤ n)
    (hi : Fintype.card (Positions L) ≤ n)


structure Probe (n : ℕ) (Z : Set ℂ) (R : ∀ i, Placement α D (B i)) (f : Config B → ℂ)
    (T : Replay.System α D) : Prop where
  good : Good T.Good (scan n Z)
  input : T.Has (arena R) (vecMulVec f (star f))
  arithmetic : Filtration.ReplayOp.Arithmetic T

variable (hA : A.localAt R (Probe n Z R f))

omit [Fintype D] [DecidableEq D] [Nonempty D] in
include hs hl hA in
theorem available_support (t : I) : A.single (R t) (K t) := by
  apply hA.one
  intro T q _
  exact T.support (reduced_psd _ _) ((hl t).regular (fun z hz => q.good z (Or.inl (Or.inl hz))))
    (hs t) (T.reduce q.input (single R t))

omit [∀ i, DecidableEq (J i)] in
include H hf h hs hl hx hk hy hA in
theorem available_branches : Supports A R E f := by
  have he (u : I) := (h u).sectors
  have hs' (u : I) : SupportOf (reduced f (Change.Bundle.one B u)) (∑ j, E u j) :=
    (h u).total.symm ▸ hs u
  have hb := (family_sectors he).bound.trans hy
  have hm := marginal_in H he (fun u => (h u).gate) hs' hf hl hx hb hk
  intro t a
  apply hA.one
  intro T q g
  have hc := T.branch (R := R) he (fun j b => g.one j _ ((h j).has b)) q.input a
  have hu := (hm a t).regular (fun z hz => q.good z (Or.inl (Or.inr hz)))
  exact T.support (reduced_psd _ _) hu (powerAt_support _) (T.reduce hc (single R t))

include H hf h hg hs hr hl hx hk hy hw hi hA in
theorem available_cuts (hg' : ∀ t s, A.double (R t) ((L t).gate s)) :
    Cuts L A R f := by
  intro t i s hj M c hn hc W hw'
  have hb := family_in L H hf h hg hs hr hl hx hk hy hw hi t i s hj
  obtain ⟨T,q,ha,hi'⟩ := hA.replay t hw'
  obtain ⟨hq,hk'⟩ := hb.cut (G := T.Good) (fun z hz => q.good z (Or.inr hz)) hn hc
  refine ⟨T,(arena R).pair (arena R),ha,hk',?_⟩
  rw [hc]
  apply q.arithmetic.scale hq
  exact T.retained (L := L) (R := R) (fun u => (h u).sectors)
    (fun j b => hi'.one j _ ((h j).has b)) (fun j u => hi'.two j _ (hg' j u))
    q.input t i s

end Mass

end Holant.Pauli

