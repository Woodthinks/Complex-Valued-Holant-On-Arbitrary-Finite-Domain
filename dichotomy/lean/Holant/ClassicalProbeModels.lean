import Holant.ClassicalMassProbe
import Holant.ClassicalSiteRegister

/-!
# Selection after independent changes of local weights

The physical edge supports are fixed in the ambient sites. Each
vertex may use a separate available ket with the same supports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}

structure Prepared (N : Sites S I B) (f : ∀ v, Config (Local I B v) → ℂ)
    (n : ℕ) (Z : Set ℂ) : Prop where
  available : ∀ v, Available (N.P v) S (f v)
  supports : ∀ v t, SupportOf (reduced (f v) (Change.Bundle.one (Local I B v) t)) (N.active ⟨v,t⟩)
  spectra : ∀ v t, In Z (reduced (f v) (Change.Bundle.one (Local I B v) t))
  arity : ∀ v, Fintype.card (I v) ≤ n
  width : ∀ p, Fintype.card (B p) ≤ n
  slots : ∀ v, ∑ i, Fintype.card (B ⟨v,i⟩) ≤ n
  volume : ∀ v, Fintype.card (Config (Local I B v)) ≤ n
  square : ∀ v, Fintype.card (Config (Local I B v) × Config (Local I B v)) ≤ n

structure Observes (N : Sites S I B) (f : ∀ v, Config (Local I B v) → ℂ)
    (n : ℕ) (Z : Set ℂ) (A : Audience α D) (R : ∀ p, Placement α D (B p)) : Prop where
  read : ∀ v, A.localAt (fun i => R ⟨v,i⟩) (Mass.Probe n Z (fun i => R ⟨v,i⟩) (f v))
  full : ∀ p, A.double (R p) (flipGate (Equiv.prodComm (B p) (B p)))
  along : ∀ t : N.Sources, A.DualAt (R t.val) (R (N.σ t.val)) (N.e t.val)
  back : ∀ t : N.Sources, A.DualAt (R (N.σ t.val)) (R t.val) (N.e t.val).symm

namespace Selection

variable (W : N.Selection)

abbrev ketAt (f : ∀ v, Config (Local I B v) → ℂ) (v : V) (a : W.LabelsAt v) :=
  Slot.Array.localKet (W.grids v) (f v) a

def CompleteAt (f : ∀ v, Config (Local I B v) → ℂ) : Prop :=
  ∀ v, ∃ c : W.LabelsAt v → ℂ, (∀ a, c a ≠ 0) ∧
    ∀ a, W.ketAt f v a ≠ 0 → Change.Ready (c a • W.ketAt f v a)

structure ReplayedAt (A : Audience α D) (R : ∀ p, Placement α D (B p))
    (f : ∀ v, Config (Local I B v) → ℂ) : Prop where
  qualified : W.Qualified A R
  supports : ∀ v, Slot.Array.Supports A (fun i => R ⟨v,i⟩) (W.E v) (f v)
  cuts : ∀ v, Slot.Array.Cuts (W.grids v) A (fun i => R ⟨v,i⟩) (f v)

variable [DecidableEq D] [Nonempty D]

theorem completeAt (H : Physical S) (hf : N.Prepared f n Z) (h : W.ReplayedAt A R f) :
    W.CompleteAt f := by
  intro v
  exact Slot.Array.ready (W.grids v) (A := A) (R := fun i => R ⟨v,i⟩)
    (K := fun i => N.active ⟨v,i⟩) H (hf.available v) (fun i => (h.qualified ⟨v,i⟩).1)
    (hf.supports v) (fun i => N.active_ne ⟨v,i⟩)
    (fun i => (h.qualified ⟨v,i⟩).2) (h.supports v) (h.cuts v)

variable (H : Physical S) (v : V) (a : W.LabelsAt v)

theorem ketAt_available (hf : Available (N.P v) S (f v)) (c : ℂ) :
    (W.history H v a).Has (arena (N.P v)) (expand (W.localChart v a)
      (vecMulVec (c • W.ketAt f v a) (star (c • W.ketAt f v a)))) := by
  have h0 : (W.history H v a).Has (arena (N.P v))
      (vecMulVec (project (W.E v) (f v) a) (star (project (W.E v) (f v) a))) :=
    ⟨_,conditioned H (fun t => (W.item ⟨v,t⟩).panel.sectors)
      (fun t => (W.item ⟨v,t⟩).panel.gate) hf,rfl⟩
  have he : W.localChart v a *ᵥ W.ketAt f v a = project (W.E v) (f v) a :=
    Slot.Array.restore (W.grids v) _ _
  rw [Channel.expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    Matrix.mulVec_smul,he]
  have hs {X : Type} (x : X → ℂ) :
      vecMulVec (c • x) (star (c • x)) = (c * star c) • vecMulVec x (star x) := by
    ext i j
    simp only [Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,Matrix.smul_apply,
      smul_eq_mul,star_mul']
    ring
  rw [hs]
  exact h0.smul _

theorem registeredAt (hf : Available (N.P v) S (f v)) {c : ℂ} (hr : Ready (c • W.ketAt f v a)) (j : W.Positions v)
    (hd : 1 < hr.ranks.dim j) (hn : ∀ i, i ≠ j → hr.ranks.rank {i,j} ≠ 1) :
    (W.history H v a).Registered (arena (N.P v)) (Slot.chart (W.localChart v a) j) :=
  (W.history H v a).unpaired H (Slot.Array.grid (W.grids v)) a
    (family_sectors (fun t => (W.item ⟨v,t⟩).panel.sectors)) (W.history H v a).has
    (Slot.Array.available (W.grids v) H (fun i => (W.item ⟨v,i⟩).gates))
    hr (W.ketAt_available H v a hf c) hd hn


end Selection

end Sites

end Holant.Pauli

