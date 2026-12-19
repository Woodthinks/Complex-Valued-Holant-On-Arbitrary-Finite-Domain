import Holant.ScalarCoverRouteRead

/-! A route table and its unnumbered matrix have the same entries in the
same underlying coordinate types. -/

set_option autoImplicit false
set_option maxHeartbeats 120000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

private theorem readsSame_symm {X Y : Type} (e : X ≃ Y) (same : ReadsSame e) : ReadsSame e.symm := by
  intro x
  have h := same (e.symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem submatrix_heq_of_reads_same {K X Y A B A' B' : Type} [Nonempty X] [Nonempty Y]
    (M : Matrix X Y K) (l : A ≃ X) (r : B ≃ Y) (l' : A' ≃ X) (r' : B' ≃ Y)
    (hl : ReadsSame l) (hr : ReadsSame r) (hl' : ReadsSame l') (hr' : ReadsSame r') :
    HEq (M.submatrix l r) (M.submatrix l' r') := by
  let x : X := Classical.arbitrary X
  let y : Y := Classical.arbitrary Y
  have hx : A = A' := (type_eq_of_heq (hl (l.symm x))).symm.trans (type_eq_of_heq (hl' (l'.symm x)))
  have hy : B = B' := (type_eq_of_heq (hr (r.symm y))).symm.trans (type_eq_of_heq (hr' (r'.symm y)))
  subst A'
  subst B'
  apply heq_of_eq
  exact Matrix.ext fun i j => congrArg₂ M (eq_of_heq ((hl i).trans (hl' i).symm))
    (eq_of_heq ((hr j).trans (hr' j).symm))

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {n : ℕ} (idx : B.PureWire edge x ≃ Fin n)

theorem routeTable_heq_tip (M : ∀ p : CoverPair x T, PairTable x T p) (p : CoverPair x T) :
    HEq (B.routeTable edge x h hal T idx M p) ((M p).submatrix
      (B.axisRead edge x h p.1 ((T p.1).ready.tip p.2.val false)).symm
      (B.axisRead edge x h p.1 ((T p.1).ready.tip p.2.val true)).symm) := by
  rcases p with ⟨u,p⟩
  let tip (b : Bool) := (T u).ready.tip p.val b
  let row (b : Bool) := W.Row u.2 (x u.1 u.2).val (tip b)
  let m : Matrix (row false) (row true) ℂ := M ⟨u,p⟩
  let e (b : Bool) := B.axisRead edge x h u (tip b)
  let read (b : Bool) := B.routeRead edge x h hal T idx ⟨u,p⟩ b
  have live (b : Bool) : Nonempty (row b) :=
    (W.item ⟨u.2,(tip b).1⟩).L.live ((x u.1 u.2).val (tip b).1) (tip b).2
  have he (b : Bool) : ReadsSame (e b) := B.axisRead_heq edge x h u (tip b)
  have hr (b : Bool) : ReadsSame (read b) := B.routeRead_heq edge x h hal T idx ⟨u,p⟩ b
  have hm := @submatrix_heq_of_reads_same ℂ (row false) (row true) _ _ _ _ (live false) (live true)
    m (read false) (read true) (e false).symm (e true).symm (hr false) (hr true)
    (readsSame_symm (e false) (he false)) (readsSame_symm (e true) (he true))
  exact hm

theorem routeTable_heq_from_reads (M : ∀ p : CoverPair x T, PairTable x T p) (p : CoverPair x T) :
    HEq (B.routeTable edge x h hal T idx M p) ((M p).submatrix
      (B.axisRead edge x h p.1 p.2.val.val.1).symm (B.axisRead edge x h p.1 p.2.val.val.2).symm) := by
  rcases p with ⟨u,p⟩
  exact B.routeTable_heq_tip edge x h hal T idx M ⟨u,p⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
