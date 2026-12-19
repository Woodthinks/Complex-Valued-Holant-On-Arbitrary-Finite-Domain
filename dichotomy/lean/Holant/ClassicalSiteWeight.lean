import Holant.ClassicalSiteReady
import Holant.ClassicalPairMass

/-!
# A single tuple-independent choice of weights at every incidence

The weight on a virtual axis depends only on its physical incidence,
sector label and axis. In particular the inverse quarter-powers can be
applied without inspecting which pair or registered factor is present.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites.Selection

open Conditional Replay Slot Change

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} (W : N.Selection)

omit [Fintype V] in
theorem positive (N : Sites S I B) (p : Σ v, I v) : (N.rho p).PosSemidef :=
  reduced_psd (N.ket p.1) (Change.Bundle.one (Local I B p.1) p.2)

variable [∀ p, DecidableEq (B p)]

structure Weights (W : N.Selection) where
  z : ∀ p, W.J p → ℂ
  M : ∀ p j i, Op ((W.item p).L.T j i)
  full : ∀ p j i, (M p j i).PosDef
  pos : ∀ p j, 0 < z p j
  chart : ∀ p j, ((W.item p).L.V j)ᴴ * N.rho p * (W.item p).L.V j =
    z p j • Change.kron (M p j)
  intertwine : ∀ p j s, powerAt (positive N p) s * (W.item p).L.V j =
    (W.item p).L.V j * (powerSpecialization s (z p j) •
      Change.kron (fun i => powerAt (full p j i).posSemidef s))

variable [DecidableEq D] [Nonempty D]

theorem weights (H : Physical S) : Nonempty W.Weights := by
  have h (p : Σ v, I v) (j : W.J p) :=
    Filtration.Positive.incidence (W.item p).L H (positive N p)
      ((Assembly.single (N.P p.1) p.2).marginal (N.available p.1))
      (W.item p).panel.sectors (W.item p).panel.gate
      ((W.item p).panel.total.symm ▸ N.supports_rho p)
      (fun i => (W.item p).gates {i}) j
  choose z M full pos chart intertwine using h
  exact ⟨⟨z,M,full,pos,chart,intertwine⟩⟩

variable {W} {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  (F : W.Weights) (v : V) (a : W.LabelsAt v)

abbrev Weights.axis (x : W.Positions v) : Op (W.Row v a x) := F.M ⟨v,x.1⟩ (a x.1) x.2

omit [DecidableEq D] [Nonempty D] in
theorem Weights.axis_full (x : W.Positions v) : (F.axis v a x).PosDef :=
  F.full ⟨v,x.1⟩ (a x.1) x.2

theorem Weights.ray (H : Physical S) (h : W.Replayed A R) (ha : W.ket v a ≠ 0)
    (x : W.Positions v) :
    ∃ b : ℂ, 0 < b ∧ reduced (W.ket v a) (Change.Bundle.one (W.Row v a) x) =
      b • F.axis v a x := by
  rcases x with ⟨t,i⟩
  exact Filtration.Positive.licensed_axis (W.grids v) a t i
    (A := A) (R := fun i => R ⟨v,i⟩) (K := fun i => N.active ⟨v,i⟩)
    H (N.available v) (fun i => (h.qualified ⟨v,i⟩).1)
    (fun i => N.supports_rho ⟨v,i⟩) (h.supports v t) ha
    (F.full ⟨v,t⟩ (a t)) (F.chart ⟨v,t⟩ (a t))

theorem Weights.scaled (H : Physical S) (h : W.Replayed A R) (ha : W.ket v a ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (x : W.Positions v) :
    ∃ b : ℂ, 0 < b ∧ reduced (c • W.ket v a) (Change.Bundle.one (W.Row v a) x) =
      b • F.axis v a x := by
  obtain ⟨b,hb,e⟩ := F.ray v a H h ha x
  refine ⟨_,mul_pos (Slot.Array.scaled hc) hb,?_⟩
  rw [reduced_scale,e,smul_smul]

theorem Weights.pair (H : Physical S) (h : W.Replayed A R) (ha : W.ket v a ≠ 0)
    {c : ℂ} (hc : c ≠ 0) {x y : W.Positions v}
    (Q : Paired (c • W.ket v a) x y) :
    let U := Q.filter (F.axis_full v a x) (F.axis_full v a y)
    ∃ z : ℂ, 0 < z ∧ U * Uᴴ = z • 1 ∧ Uᴴ * U = z • 1 := by
  obtain ⟨b,hb,e⟩ := F.scaled v a H h ha hc x
  obtain ⟨d,hd,g⟩ := F.scaled v a H h ha hc y
  exact Q.proportional (F.axis_full v a x) (F.axis_full v a y) hb hd e g

end Sites.Selection

end Holant.Pauli

