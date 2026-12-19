import Holant.MachineSectorSum
import Holant.MachineTerminalSectorFrames
import Holant.PackedTerminalSectors

/-! Sum the sectors named by the terminal scan. Labels with a zero
projector have no coordinates and hence contribute zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Routing
open Channel.Filtration ClassicalSum Chart Matrix
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x, Field (L x)]
  {J : X → Type} [∀ x, Field (J x)] [∀ x, Algebra (S x).K (J x)] {e : Index J}
  {w d b n : ℕ}
  {P : ∀ a : Data.HeadRequest S, Fin n → Matrix D D (J a.1)}

private theorem carrier_empty {Y : Type} [Field Y] (r : Fin (Fintype.card D + 1))
    (U : Matrix D (SectorCarrier r) Y) (V : Matrix (SectorCarrier r) D Y)
    (uv : U * V = 0) (vu : V * U = 1) : IsEmpty (SectorCarrier r) := by
  have z : (1 : Matrix (SectorCarrier r) (SectorCarrier r) Y) = 0 := by
    calc
      1 = (V * U) * (V * U) := by rw [vu,one_mul]
      _ = V * (U * V) * U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [uv,Matrix.mul_zero,Matrix.zero_mul]
  exact ⟨fun i => one_ne_zero (by simpa only [Matrix.one_apply_eq,Matrix.zero_apply] using congrFun (congrFun z i) i)⟩

/-- The panel's physical choices enumerate all nonzero head projectors.
The local block values are measured in these same reciprocal frames. -/
theorem terminal_sum_eq
    (φ : ∀ x,J x →+* L x)
    (F : SectorFrames ((Data.wireIndex S).inspect enc) (e.pull Sigma.fst) P)
    (A : ∀ x, (S x).C → Matrix D D (S x).K)
    (padded : ∀ a, Cut.Padded (P a))
    (total : ∀ x e, (∑ j, P ⟨x,e⟩ j) = (A x e).map (algebraMap (S x).K (J x)))
    (active : ∀ x v i, Images.Range (Physical.localFlatten (S x).table v i)
      (if Physical.dual (S x).pin v i then (A x (Physical.edge (S x).pin v i))ᵀ
        else A x (Physical.edge (S x).pin v i)))
    (panel : X → Panel w)
    (frame : ∀ x,(panel x).choice → Option (Block (panel x).wire (L x) d b))
    (names : ∀ x, (panel x).choice ↪ ((S x).C → Fin n))
    (covers : ∀ x q, (∀ e, P ⟨x,e⟩ (q e) ≠ 0) → q ∈ Set.range (names x))
    (values : ∀ x a, Block.contraction (frame x a) =
      φ x ((S x).terminalSectorValue (algebraMap (S x).K (J x))
        (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (names x a))) (x : X) :
    (∑ a, Block.contraction (frame x a)) = φ x (algebraMap (S x).K (J x) ((S x).value)) := by
  rw [(S x).value_terminal_sectors _ _ _ (A x) (fun e => P ⟨x,e⟩)
    (fun e => padded ⟨x,e⟩) (fun e => F.projection ⟨x,e⟩) (fun e j => (F.inverse ⟨x,e⟩ j).trans (by
      ext a b
      simp only [Matrix.one_apply]
      split <;> simp [*]))
    (total x) (active x),map_sum]
  let val (q : (S x).C → Fin n) :=
    φ x ((S x).terminalSectorValue (algebraMap (S x).K (J x))
      (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) q)
  have zero (q : (S x).C → Fin n) (hq : q ∉ Set.range (names x)) : val q = 0 := by
    obtain ⟨e,he⟩ := not_forall.mp (fun live => hq (covers x q live))
    have empty := carrier_empty (F.size ⟨x,e⟩ (q e)) _ _
      ((F.projection ⟨x,e⟩ (q e)).trans (not_not.mp he)) (F.inverse ⟨x,e⟩ (q e))
    let _ : IsEmpty (∀ e',(SectorCarrier (F.size ⟨x,e'⟩ (q e')))) :=
      ⟨fun z => empty.false (z e)⟩
    unfold val Data.terminalSectorValue
    rw [Fintype.sum_empty,map_zero]
  exact Fintype.sum_of_injective (names x) (names x).injective
    (fun a => Block.contraction (frame x a)) val zero (values x)

theorem Panel.block_zero_of_empty {K : Type} [Field K] [DecidableEq K] (P : Panel w)
    (B : P.choice → Option (Block P.wire K d b)) (empty : ¬P.batch.inhabited)
    (clear : ∀ a, (∑ j,Block.lines (B a) j) ≠ 0 →
      (Block.clear (B a) ↔ ∀ j,(P.batch.trial j).accepts a)) (a : P.choice) :
    Block.contraction (B a) = 0 := by
  by_contra live
  rw [← Block.compute_correct] at live
  obtain ⟨lines,cycles⟩ := (Block.live_iff (B a)).mp live
  exact empty (P.batch.early ((clear a lines).mp cycles))

end Holant.Oracle.Routing
