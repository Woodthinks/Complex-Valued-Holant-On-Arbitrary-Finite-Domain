import Holant.ChannelFlagEmpiricalScan
import Holant.ChannelFlagBooksSpin

/-! Normalize the unique coefficient of a nullary local ket to one in
the initial torus. Its original coefficient is retained in the descent
scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Change Assembly Gauge
open Holant.Pauli.Torus Channel.Filtration.Local
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (N : Sites S I (fun _ => D))

omit [DecidableEq D] in
theorem normalized_nullary (v : V) :
    ∃ c : ℂ,c ≠ 0 ∧ NormOne (c • N.activeKet v) ∧
      Included (N.P v) S (N.maps v) (c • N.activeKet v) ∧
      (∀ i : I v,(reduced (c • N.activeKet v) (Change.Bundle.one (Local I N.Kept v) i)).PosDef) ∧
      (IsEmpty (I v) → c • N.activeKet v = 1) := by
  by_cases h : IsEmpty (I v)
  · let _ := h
    let x : Config (Local I N.Kept v) := fun i => isEmptyElim i
    have hx : N.activeKet v x ≠ 0 := by
      intro he
      exact N.active_live v (funext fun y => (congrArg (N.activeKet v) (Subsingleton.elim y x)).trans he)
    let c := (N.activeKet v x)⁻¹
    have he : c • N.activeKet v = 1 := by
      funext y
      rw [Subsingleton.elim y x]
      exact inv_mul_cancel₀ hx
    refine ⟨c,inv_ne_zero hx,?_,(N.included v).scale c,fun i => isEmptyElim i,fun _ => he⟩
    rw [he]
    simp [NormOne]
  obtain ⟨c,hc,hn,hi,hp⟩ := N.normalized v
  exact ⟨c,hc,hn,hi,hp,fun e => (h e).elim⟩

theorem toral_with_nullary_one (H : Physical S) :
    ∃ r : N.Toral, ∀ v,IsEmpty (I v) → N.rescaled r.c v = 1 := by
  choose c hc hn hg hf he using N.normalized_nullary
  let L : Torus.System N.returnSet (N.rescaled c) N.sides N.orientedEquiv :=
    ⟨fun v => (hg v).spot H (hn v) (hf v),
      fun t => ⟨N.oriented_gates t,N.normalized_opposite c hc hn t⟩⟩
  obtain ⟨T⟩ := L.choices
  obtain ⟨Q,hQ⟩ := System.diagonal_exists T
  obtain ⟨a,ha⟩ := hQ.names N.code
  exact ⟨⟨c,hc,L,T,Q,hQ,a,ha⟩,he⟩

omit [DecidableEq D] in
theorem Toral.updated_nullary_one (r : N.Toral) (w t : ∀ v,Directions (r.localDirections v))
    (v : V) (h : IsEmpty (I v)) (he : N.rescaled r.c v = 1) : r.updated w t v = 1 := by
  let _ := h
  have heq {X Y : I v → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
      (A : ∀ i,Matrix (X i) (Y i) ℂ) : kron A *ᵥ (1 : Config Y → ℂ) = (1 : Config X → ℂ) := by
    funext x
    simp [Matrix.mulVec,dotProduct,kron]
  change kron (N.maps v) *ᵥ (kron (r.spins (t v)) *ᵥ
    (kron _ *ᵥ N.rescaled r.c v)) = 1
  rw [he,heq,heq,heq]

namespace Selection
open Channel.Filtration.Physical (Input)
open Plan.Viewed

omit [DecidableEq D] in
theorem ket_nullary_one {W : N.Selection} (F : W.Slots) (f : Input ℂ D I) (v : V)
    (h : IsEmpty (I v)) (he : f v = 1) (a : W.LabelsAt v) : Plan.Viewed.ket F f v a = 1 := by
  let _ := h
  let _ : IsEmpty (W.Positions v) := ⟨fun i => isEmptyElim i.1⟩
  funext x
  simp [Plan.Viewed.ket,Selection.ketAt,Slot.Array.localKet,Slot.Array.chart,he,
    Change.CutProfile.productFrame,kron,Matrix.mulVec,dotProduct]

end Selection

end Holant.Pauli.Sites

namespace Holant.Many.Restart.Data
open Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection (filteredAt)
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}

theorem empiricalScan_nullary (d : Data v pin X) {b : ℕ} (hb : ∀ u,Fintype.card (I u) ≤ b) :
    ∃ s : EmpiricalScan d b, ∀ t u, IsEmpty (I u) → s.r.updated s.adjusted t u = 1 := by
  obtain ⟨r,hn⟩ := d.sites.toral_with_nullary_one d.valid
  obtain ⟨w,hw,hf⟩ := d.empirical r hb
  choose z hz hs using fun u => r.correction (w u) d.valid (d.directions r) (hw u) (hb u)
  obtain ⟨U,Y,l,ha,hc,hl,hr,_,hu,he⟩ := Sites.Scan.run d.valid hf
    (Sites.Observes.gather d.sites (filteredAt r w) _ _ (ReplayOp.position D)) (d.scanLayout hb)
  obtain ⟨A,hA⟩ := Y.selection.diagonalize r d.valid
  let s : EmpiricalScan d b := ⟨hb,r,w,z,hw,hz,hs,hf,U,Y,l,ha,hc,hl,hr,hu,he,A,hA⟩
  exact ⟨s,fun t u h => Sites.Toral.updated_nullary_one d.sites r s.adjusted t u h (hn u h)⟩

end Holant.Many.Restart.Data
