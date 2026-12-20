import Holant.ScalarCoverFibre
import Holant.ScalarCoverNativeData
import Holant.ScalarEmpiricalResidue

/-! Occupied labels agree at the two ends of every wire.
The comparison with physical labels uses no contraction theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) {f : Input ℂ D I}
  (edge : C → Equiv.Perm Unit) (x : Unit → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

def sectorLabels (q : ∀ e, W.J (headAt pin e)) (v : V) : W.LabelsAt v :=
  fun i => (B.rename ⟨v,i⟩).block.symm (q (pin ⟨v,i⟩).1)

theorem sectorLabels_read (q : ∀ e, W.J (headAt pin e)) (v : V) (i : I v) :
    (B.rename ⟨v,i⟩).block (B.sectorLabels q v i) = q (pin ⟨v,i⟩).1 :=
  (B.rename ⟨v,i⟩).block.apply_symm_apply _

theorem compatible_sector_of_live (q : ∀ e, W.J (headAt pin e))
    (live : ∀ v, W.ketAt f v (B.sectorLabels q v) ≠ 0) :
    ∃ a : Unit → ∀ v, Occupied W f v,
      (∀ u e, (B.branchNetwork f).label e true
        (a (edge e u) ((B.branchNetwork f).site e true)) =
          (B.branchNetwork f).label e false (a u ((B.branchNetwork f).site e false))) ∧
        (fun e => B.coverSector a ((),e)) = q := by
  let z (v : V) : Occupied W f v := ⟨B.sectorLabels q v,live v⟩
  have read (e : C) (b : Bool) : (B.branchNetwork f).label e b (z (pin.symm (e,b)).1) = q e := by
    let p := pin.symm (e,b)
    have eq := B.branchNetwork_label_heq e b (z p.1)
    have rename := (B.rename p).on_block ((z p.1).val p.2)
    have value := B.sectorLabels_read q p.1 p.2
    refine eq_of_heq (eq.trans (rename.symm.trans (value.heq.trans ?_)))
    change HEq (q (pin (pin.symm (e,b))).1) (q e)
    rw [Equiv.apply_symm_apply]
  exact ⟨fun _ => z,fun _ e => (read e true).trans (read e false).symm,funext fun e => read e false⟩

include h in
theorem cover_label_at_port (u : Unit × V) (i : I u.2) :
    (B.rename ⟨u.2,i⟩).block ((x u.1 u.2).val i) =
      B.coverSector x ((),(pin ⟨u.2,i⟩).1) := by
  have idx : ((liftPin pin edge) ⟨u,i⟩).1 = ((),(pin ⟨u.2,i⟩).1) :=
    Prod.ext (Subsingleton.elim _ _) rfl
  have transport {a b : Unit × C} (eq : a = b) : HEq (B.coverSector x a) (B.coverSector x b) := by
    subst b
    rfl
  exact eq_of_heq ((B.coverBlock edge x h u i).heq.trans (transport idx))


end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  {book : NormalBook n} {edge : Fin G.edges → Equiv.Perm Unit}
  {q : ∀ e,n.scan.Selection.J (headAt (Many.ends G) e)}
  (s : book.NativeSector edge q)

local notation "B" => n.placement.viewed

theorem port_label (v : Fin G.vertices) (i : ports G v) :
    ((B).rename ⟨v,i⟩).block ((s.occupation () v).val i) =
      q (Channel.Filtration.Physical.edge (Many.ends G) v i) :=
  ((B).cover_label_at_port edge s.occupation s.compatible ((),v) i).trans
    (congrFun s.labels (Channel.Filtration.Physical.edge (Many.ends G) v i))


end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
