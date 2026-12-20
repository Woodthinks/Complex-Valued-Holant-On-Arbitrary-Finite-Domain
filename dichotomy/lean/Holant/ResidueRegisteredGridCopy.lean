import Holant.ResidueRegisteredCenterCopies
import Holant.ClassicalRouteAnchor

/-! Convert a controlled family of concrete matrix-space centers
to one copy gate on a relabelled sector catalogue. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Pauli.Slot.Grid
open Matrix Channel Cook.Directed Conditional Display UniformCenter Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X J I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype J] [DecidableEq J] [Fintype I] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D X} {E : J → Op X}
  (L : Grid E)

omit [DecidableEq J] in
theorem resolved_control (H : Physical S) (code : Code S P E) (slot : L.I)
    (gate : (P.pair P).Allows S (L.gate {slot}))
    (e : I ≃ J) (i₀ : I) {T : I → Type} [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)]
    (line : ∀ i,T i → Op (X × X))
    (sectors : ∀ i,Sectors (line i))
    (M : I → Op ((X × X) × (X × X))) (positive : ∀ i,(M i).PosSemidef)
    (center : (P.pair (Physical.matrices (Physical.matrices P))).Allows S
      (Register.control (E ∘ e) M))
    (matchesCenter : ∀ i,Produces (L.matrixSector slot (e i)) (line i) (M i)) :
    (P.pair ((Physical.matrices P).pair (Physical.matrices P))).Allows S
      (Register.control (E ∘ e) (fun i => Register.control (line i) (line i))) := by
  let h : History S := { A := X, J := I, P := P, E := E ∘ e, code := code.rename e, val := i₀ }
  have ctrl : h.Controls (Physical.matrices P) (fun i => L.matrixSector slot (e i)) := by
    change (P.pair (Physical.matrices P)).Allows S
      (Register.control (E ∘ e) (fun i => L.matrixSector slot (e i)))
    have r := L.matrixSector_control H code slot gate
    have eq : Register.control (E ∘ e) (fun i => L.matrixSector slot (e i)) =
        Register.control E (L.matrixSector slot) :=
      e.sum_comp (fun j => E j ⊗ₖ L.matrixSector slot j)
    exact eq.symm ▸ r
  exact Produces.control H h P line (fun i => L.matrixSector slot (e i)) M positive center
    ctrl (fun i => (space_positive (L.position slot (e i))).isHermitian.eq) sectors matchesCenter

end Holant.Pauli.Slot.Grid
