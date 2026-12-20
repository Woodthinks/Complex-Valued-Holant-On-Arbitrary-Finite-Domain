import Holant.ScalarCoverRegisteredNumbering
import Holant.ScalarCoverFrames

/-! The ordinal attached to a carrier element is unchanged by the
dependent transports along a numbered retained edge. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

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
  {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)

theorem carrierOrdinal {X Y : Type} [fx : Fintype X] [fy : Fintype Y]
    {z : X} {w : Y} (h₀ : HEq z w) :
    (@Fintype.equivFin X fx z).val = (@Fintype.equivFin Y fy w).val := by
  have same := type_eq_of_heq h₀
  subst Y
  have ft : fx = fy := Subsingleton.elim _ _
  subst fy
  rw [eq_of_heq h₀]

theorem retainedRead_heq (u : Ω × V) (i : retained x u)
    (z : B.numberedRetainedCarrier edge x idx (B.numberedRetainedEnds edge x h hal idx ⟨u,i⟩).1) :
    HEq (B.numberedRetainedRead edge x h hal idx u i z) z := by
  let d := (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1
  let carrier := fun e : B.KeptWire edge x => B.axisCarrier x e.val
  let c := Equiv.cast (congrArg carrier (idx.symm_apply_apply d))
  let a := Equiv.cast (congrArg carrier (B.fibreKeptEnds_first edge x h hal u i))
  let b := Equiv.cast (congrArg (B.axisCarrier x) (B.keptArg_index edge x h hal u i))
  let e := B.axisRead edge x h u i.val
  have cancel : HEq (e.symm (b (a (c z)))) (b (a (c z))) := by
    have forward := B.axisRead_heq edge x h u i.val (e.symm (b (a (c z))))
    change HEq (e (e.symm _)) _ at forward
    rw [Equiv.apply_symm_apply] at forward
    exact forward.symm
  have first : HEq (b (a (c z))) (a (c z)) :=
    cast_heq (congrArg (B.axisCarrier x) (B.keptArg_index edge x h hal u i)) _
  have mid : HEq (a (c z)) (c z) :=
    cast_heq (congrArg carrier (B.fibreKeptEnds_first edge x h hal u i)) _
  have last : HEq (c z) z := cast_heq (congrArg carrier (idx.symm_apply_apply d)) _
  exact cancel.trans (first.trans (mid.trans last))

theorem retainedRead_symm_heq (u : Ω × V) (i : retained x u)
    (z : W.Row u.2 (x u.1 u.2).val i.val) :
    HEq ((B.numberedRetainedRead edge x h hal idx u i).symm z) z := by
  have eq := B.retainedRead_heq edge x h hal idx u i
    ((B.numberedRetainedRead edge x h hal idx u i).symm z)
  rw [Equiv.apply_symm_apply] at eq
  exact eq.symm

theorem finiteOrdinal_cast {Y : Type} (d : Y → ℕ) {a b : Y} (h₀ : a = b) (z : Fin (d a)) :
    (Equiv.cast (congrArg (fun t => Fin (d t)) h₀) z).val = z.val := by
  subst b
  rfl

end Holant.Pauli.Sites.Selection.Plan.Viewed
