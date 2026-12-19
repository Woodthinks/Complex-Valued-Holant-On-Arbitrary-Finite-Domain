import Holant.ClassicalScanNumber

/-!
# A common first register and slot on each incident edge
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {t : N.Sources}

namespace Scan

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)]
  {f : ∀ v, Change.Config (Local I B v) → ℂ} {n : ℕ} {Z : Set ℂ}

theorem initial (H : Physical S) (hf : N.Prepared f n Z) (ha : N.Observes f n Z A R) :
    ∃ W : N.Scan, W.selection.Scanned A R ∧
      ∀ p, Fintype.card (W.slot p).U.J = 1 ∧ Fintype.card (W.slot p).U.L.I = 1 := by
  have base (p : Σ v, I v) :
      ∃ U : N.Numbered p, U.U.Screened A R ∧
        Fintype.card U.U.J = 1 ∧ Fintype.card U.U.L.I = 1 := by
    have h : A.single (R p) (N.active p) := by
      obtain ⟨v,t⟩ := p
      exact Mass.available_support (K := fun i => N.active ⟨v,i⟩)
        (hf.supports v) (hf.spectra v) (ha.read v) t
    have hi : N.active p * N.active p = N.active p := by
      have he : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
      rw [active,Matrix.mul_assoc,← Matrix.mul_assoc (N.inclusion p)ᴴ,he,Matrix.one_mul]
    have hg : RegisterAt A (R p) S (N.position p) (N.active p) (fun _ : Unit => N.active p) :=
      ⟨Conditional.singleton (N.supports_rho p).hermitian hi (N.active_ne p) (N.oriented p).gate,
        fun _ => h⟩
    exact ⟨Numbered.atomic H (R := R) hg (ha.full p),Profile.atomic_screened H
      (R := R) hg (ha.full p),Fintype.card_unit,Fintype.card_unit⟩
  choose U hu hs using fun t : N.Sources => base t.val
  let L : ∀ t : N.Sources ⊕ N.Sources, N.Numbered (N.sides t)
    | .inl t => U t
    | .inr t => (U t).reverse (t := t)
  let Q := Equiv.piCongrLeft N.Numbered N.sides L
  have hq (t : N.Sources ⊕ N.Sources) : Q (N.sides t) = L t :=
    congrFun ((Equiv.piCongrLeft N.Numbered N.sides).symm_apply_apply L) t
  have hd (t : N.Sources) : Q (N.σ t.val) = (Q t.val).reverse (t := t) := by
    have he : Q t.val = U t := hq (.inl t)
    rw [he]
    exact hq (.inr t)
  refine ⟨⟨Q,hd⟩,fun p => ?_,fun p => ?_⟩
  · change (Q p).U.Screened A R
    obtain ⟨u,rfl⟩ := N.sides.surjective p
    rw [hq]
    cases u with
    | inl t => exact hu t
    | inr t => exact (hu t).reverse (t := t) (ha.along t)
  change Fintype.card (Q p).U.J = 1 ∧ Fintype.card (Q p).U.L.I = 1
  obtain ⟨u,rfl⟩ := N.sides.surjective p
  rw [hq]
  cases u with
  | inl t => exact hs t
  | inr t => exact hs t

end Scan
end Sites

end Holant.Pauli

