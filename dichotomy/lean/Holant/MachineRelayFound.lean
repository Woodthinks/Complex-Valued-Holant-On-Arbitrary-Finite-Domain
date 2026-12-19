import Holant.MachineWeylResidue
import Holant.MachineRelayCertificate

/-!
# Recovered labelled packets and chart feasibility

Each reached slot has a complete packet over the working field.
The ordered list is used in the proof. The machine observes its
unordered range, which is exactly the set of reached vertices of
the product graph above this slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change Oracle.Chart Relay
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection} {f : ∀ v, Config (Local I B v) → ℂ}
  {F : W.Registering} {U : ∀ x : W.Point, (Op (SpaceAt x))ˣ}
  {K Ω : Type} [Field K] [Field Ω]
  {O : ValuationSubring ℂ} {ρ : O →+* Ω} {θ : K →+* Ω}
  {v : W.Visible f U O.subtype ρ θ}

structure Recovered (F : W.Registering) (U : ∀ x : W.Point, (Op (SpaceAt x))ˣ)
    {O : ValuationSubring ℂ} (ρ : O →+* Ω) (θ : K →+* Ω)
    (x : W.Point) (hx : W.witnessed x) where
  Q : Fin (packet F x hx).n → Label (SpaceAt x) K
  lift : ∀ j, Source O.subtype ρ θ ((packet F x hx).T.changed (U x).val (U x).inv j) (Q j)
  cut : Cut Q
  apply : Weyl.Applicable (Fintype.card (SpaceAt x)) (fun j => (Q j).map θ)

theorem recovered (d : Descent v.graph O.subtype ρ θ (shifted F U))
    (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    (x : W.Point) (hx : W.witnessed x) (h : W.hit f x)
    (hp : (Fintype.card (SpaceAt x) : Ω) ≠ 0) :
    Nonempty (Recovered F U ρ θ x hx) := by
  let A := packet F x hx
  let _ := A.group
  have all (j : Fin A.n) :
      ∃ M, Source O.subtype ρ θ (A.T.changed (U x).val (U x).inv j) M :=
    d.all x h _ ((shifted_iff F U x hx _).mpr ⟨j,rfl⟩)
  choose Q hQ using all
  exact ⟨⟨Q,hQ,A.T.specialized_cut (U x).inv_val d.inj hQ,
    A.T.specialized_search (U x).val_inv (U x).inv_val O ρ unit θ le_rfl hp hQ⟩⟩

theorem Recovered.range (d : Descent v.graph O.subtype ρ θ (shifted F U))
    {x : W.Point} {hx : W.witnessed x} (M : Recovered F U ρ θ x hx)
    {E : Type} (encode : ∀ i : W.Point, Label (SpaceAt i) K ↪ E) (a : E) :
    good encode O.subtype ρ θ (shifted F U) x a ↔ a ∈ Set.range (encode x ∘ M.Q) := by
  constructor
  · rintro ⟨L,P,hL,hP,rfl⟩
    obtain ⟨j,rfl⟩ := (shifted_iff F U x hx L).mp hL
    exact ⟨j,congrArg (encode x) (d.unique (i := x) (M.lift j) hP)⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,_,(shifted_iff F U x hx _).mpr ⟨j,rfl⟩,M.lift j,rfl⟩

end Holant.Pauli.Sites.Selection
