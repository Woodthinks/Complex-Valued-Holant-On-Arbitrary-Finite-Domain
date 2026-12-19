import Holant.ClassicalRoutePhaseAction
import Holant.ClassicalRouteToralTravel

/-! Each phased pure leap is an actual unphased leap with the two local
axis phases inserted. The outgoing phase is pulled through the physical
wire into the next incoming coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot Change
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}

omit [DecidableEq D] in
theorem Wire.transpose_inverse {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : W.Wire x y M) : M * Mᵀ = 1 ∧ Mᵀ * M = 1 := by
  have e {a : N.Sources} {P : N.Profile a.val} {Q : N.Profile (N.σ a.val)}
      (h : Q = P.reverse (t := a)) (j : P.Point) :
      let M := Profile.wire a h j
      M * Mᵀ = 1 ∧ Mᵀ * M = 1 := by
    subst Q
    let U : Op (P.Fiber j) := 1
    change U * Uᵀ = (1 : Op (P.Fiber j)) ∧ Uᵀ * U = (1 : Op (P.Fiber j))
    simp only [U,Matrix.transpose_one,Matrix.one_mul,and_self]
  cases h with
  | forward a j => exact e (W.dual a) j
  | backward a j =>
    rw [Matrix.transpose_transpose]
    exact (e (W.dual a) j).symm

theorem pairedWire_unphase (A : W.Diagonal r) (H : Pauli.Physical S)
    (w t : ∀ u, Directions (r.localDirections u)) (hf : W.Flat (filteredAt r w))
    {v : V} (a : W.LabelsAt v) {i j : W.Positions v} {c : ℂ}
    (hQ : Change.Ready (c • W.ketAt (r.updated w t) v a)) (hb : hQ.Bond i j)
    (Q : Change.Paired (c • W.ketAt (r.updated w t) v a) i j)
    {y : W.Point} {L : Matrix (SpaceAt (W.point v a j)) (SpaceAt y) ℂ}
    (g : W.Wire (W.point v a j) y L) :
    let B : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := Q.W
    let F : Op (SpaceAt (W.point v a i)) := axisPhase A a (t v) i
    let E : Op (SpaceAt (W.point v a j)) := (axisPhase A a (t v) j)ᵀ
    ∃ M, W.Leap (filteredAt r w) (W.point v a i) y M ∧ ∃ z : ℂ,z ≠ 0 ∧
      B*L = z • (F * M * (Lᵀ * E * L)) := by
  obtain ⟨d,hd,he⟩ := phase_formula A H a (w v) (t v)
  have hF : ProductChange (W.ketAt (filteredAt r w) v a) (W.ketAt (r.updated w t) v a) :=
    ⟨axisPhase A a (t v),fun i => (axisPhase A a (t v) i)ᴴ,d,hd,axisPhase_left A a (t v),he⟩
  have hc : c ≠ 0 := fun e => ready_live hQ (by rw [e,zero_smul])
  have hq : W.ketAt (r.updated w t) v a ≠ 0 := fun e => ready_live hQ (by rw [e,smul_zero])
  have ht : W.ketAt (filteredAt r w) v a ≠ 0 := mt hF.zero hq
  obtain ⟨b,hn,h⟩ := hf.ready v
  let hP := h a ht
  have er : hP.ranks.rank {j,i} = hQ.ranks.rank {j,i} :=
    ((hF.scaled (hn a) hc).rank (Bundle.view (W.Row v a) {j,i})).symm
  have hp : hP.Bond i j := ⟨hb.1,hb.2.1,er.trans hb.2.2⟩
  obtain ⟨U⟩ := hp.extract
  obtain ⟨z,hz,hEq⟩ := paired_phase A H a (w v) (t v) (hn a) U Q (ready_live hQ)
  let T : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := U.W
  let B : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := Q.W
  let F : Op (SpaceAt (W.point v a i)) := axisPhase A a (t v) i
  let E : Op (SpaceAt (W.point v a j)) := (axisPhase A a (t v) j)ᵀ
  refine ⟨T*L,.pair v a (b a) hP i j hp U g,z,hz,?_⟩
  change B = z • (F*T*E) at hEq
  change B*L = z • (F*(T*L)*(Lᵀ * E * L))
  rw [hEq,Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L Lᵀ (E*L),g.transpose_inverse.1,Matrix.one_mul]

end Holant.Pauli.Sites.Selection
