import Holant.ClassicalLiftVisit
import Holant.ClassicalFlowPeer

/-! The normalized matrix-space display of a vertex visit continues over
the outgoing physical wire. Opposite profiles identify both the physical
placements and the corresponding matrix-space sector projections. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

namespace Slot.Hilbert

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] (e : X ≃ Y) (U : Matrix X (A × B) ℂ)

omit [Fintype X] [Fintype Y] in
theorem lift_reverse : lift (Sites.reverse e U) =
    Sites.reverse (e.prodCongr e) (lift U) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  change factor B * raw (Sites.reverse e U) (e x,e y) (a,b) =
    Sites.reverse (e.prodCongr e) (lift U) (e.prodCongr e (x,y)) (a,b)
  rw [Sites.reverse_entry]
  change factor B * raw (Sites.reverse e U) (e x,e y) (a,b) =
    star (factor B * raw U (x,y) (a,b))
  rw [star_mul,real,mul_comm (star (raw U (x,y) (a,b)))]
  apply congrArg (factor B * ·)
  have col (V : Matrix Y (A × B) ℂ) (p : A × A) (q : Y × Y) :
      raw V q p = Slot.action V (Matrix.single p.1 p.2 1) q.1 q.2 :=
    congrFun (column V p) q
  rw [col]
  have hu : raw U (x,y) (a,b) = Slot.action U (Matrix.single a b 1) x y :=
    congrFun (column U (a,b)) (x,y)
  rw [hu]
  have Rev : Slot.action (Sites.reverse e U) (Matrix.single a b 1) =
      mirror e (Slot.action U (Matrix.single b a 1)) := by
    rw [Slot.action_apply,Slot.action_apply,← Slot.Grid.reverse_expand]
    change expand (Sites.reverse e U) (Matrix.single a b 1 ⊗ₖ (1 : Op B)) =
      expand (Sites.reverse e U) ((Matrix.single b a 1 : Op A)ᵀ ⊗ₖ (1 : Op B)ᵀ)
    rw [Matrix.transpose_one,Matrix.transpose_single]
  rw [Rev]
  change Slot.action U (Matrix.single b a 1) (e.symm (e y)) (e.symm (e x)) = _
  simp only [Equiv.symm_apply_apply]
  have h := congrFun (congrFun (Slot.action_star U (Matrix.single a b 1)) y) x
  simpa only [Matrix.conjTranspose_apply,Matrix.conjTranspose_single,star_one] using h.symm

omit [Fintype X] [Fintype Y] in
theorem space_reverse : space (Sites.reverse e U) =
    mirror (e.prodCongr e) (space U) := by
  unfold space
  rw [lift_reverse,Sites.reverse_proj]
  rfl

end Slot.Hilbert

namespace Sites

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)}

omit [Fintype V] in
theorem matrix_wire (p : Σ v, I v) :
    Placement.Order (Physical.matrices (N.position p))
      (Physical.matrices (N.position (N.σ p))).dual
      ((N.e p).prodCongr (N.e p)) := by
  have h := dual_order (N.dual p)
  rw [double_dual] at h
  simpa only [Physical.matrices,Physical.dual_pair,double_dual] using h.parallel (N.dual p)

namespace Profile

variable {t : N.Sources} (L : N.Profile t.val) (a : L.Point)

theorem reverse_matrixSector :
    (L.reverse (t := t)).L.matrixSector a.2 a.1 =
      mirror ((N.e t.val).prodCongr (N.e t.val)) (L.L.matrixSector a.2 a.1) := by
  change Slot.Hilbert.space (Sites.reverse (N.e t.val) (L.L.position a.2 a.1)) = _
  exact Slot.Hilbert.space_reverse _ _

end Profile

namespace Selection

open Slot Assembly Change

variable [DecidableEq D] {W : N.Selection}
  {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}

abbrev pointSpace (x : W.Point) := (W.item x.1).L.matrixSector x.2.2 x.2.1

omit [DecidableEq D] in
theorem Wire.sector {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : W.Wire x y M) (he : ∀ p, N.e p = Equiv.refl D) :
    W.pointSpace y = (W.pointSpace x)ᵀ := by
  have forward (t : N.Sources) (a : (W.item t.val).Point) :
      W.pointSpace ⟨N.σ t.val,Profile.flip t (W.dual t) a⟩ =
        (W.pointSpace ⟨t.val,a⟩)ᵀ := by
    have eq := fun (L : N.Profile (N.σ t.val)) (hL : L = (W.item t.val).reverse (t := t)) =>
      show L.L.matrixSector (Profile.flip t hL a).2 (Profile.flip t hL a).1 =
          ((W.item t.val).L.matrixSector a.2 a.1)ᵀ from by
        subst L
        change ((W.item t.val).reverse (t := t)).L.matrixSector a.2 a.1 = _
        rw [Profile.reverse_matrixSector,he]
        rfl
    exact eq _ (W.dual t)
  cases h with
  | forward t a => exact forward t a
  | backward t a => rw [forward t a,Matrix.transpose_transpose]

theorem visit_wire_gate (H : Pauli.Physical S) (hf : W.Flat f)
    (he : ∀ p, N.e p = Equiv.refl D) (u : V) (i j : W.Positions u) (hne : i ≠ j) :
    Route.Available S (arena (N.P u)) (family (W.E u))
      (Physical.matrices (N.position (N.σ ⟨u,j.1⟩))).dual
      (Physical.matrices (N.P u i.1)) (W.transition f u i j) := by
  have ord := N.matrix_wire ⟨u,j.1⟩
  rw [he] at ord
  have e := ord.inverse.parallel (same (Physical.matrices (N.P u i.1)))
  have h := Slot.Spread.repack e (W.visit_gate i j hf H hne)
  have eqe : (((Equiv.refl D).prodCongr (Equiv.refl D)).symm.prodCongr
      (Equiv.refl (D × D))) = Equiv.refl _ := by
    ext x <;> rfl
  simpa only [eqe, Equiv.coe_refl, Matrix.submatrix_id_id, Route.Available] using h

end Selection
end Sites
end Holant.Pauli
