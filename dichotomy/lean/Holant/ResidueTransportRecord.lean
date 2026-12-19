import Holant.MachineTransportCatalogue
import Holant.MachineScanResidue
import Holant.MachineScanObserved

/-! Retain the actual specialized trace-projection certificate, then read
that projection directly from the primal transport equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Channel.Filtration.ReplayOp Descent
open scoped Classical Kronecker ComplexOrder MatrixOrder

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Field K] [DecidableEq X] [DecidableEq Y]

section Integral

variable {v : Place K} {M : Blocks X Y}
  {F : Matrix (X × Y) Z v.A} {G : Matrix Z (X × Y) v.A}
  {P T : Matrix X X v.A} {Q : Matrix (X × X) (X × X) v.A} {c : ℂ}

/-- Specialization gives the numerical trace projector together with its
dual witness. The latter is only needed in the correctness proof. -/
theorem reduce_matched_record
    (e : M.rho = F.map v.A.subtype * G.map v.A.subtype)
    (hc : c ≠ 0) (g : G.map v.A.subtype = c • (F.map v.A.subtype)ᴴ)
    (hp : P.map v.A.subtype = Transport.support M)
    (ht : T.map v.A.subtype = Transport.reciprocal M)
    (hq : Q.map v.A.subtype = Pieces.normalized M.shared M.b)
    (r : Replay.regular (Good v) (right M.rho)) :
    Record (F.map v.reduce) (G.map v.reduce) (T.map v.reduce) (P.map v.reduce) (Q.map v.reduce) := by
  have h : Record (F.map v.A.subtype) (G.map v.A.subtype) (T.map v.A.subtype)
      (P.map v.A.subtype) (Q.map v.A.subtype) := by
    rw [hp,ht,hq]
    exact matched M e (fun _ _ => ideal hc g)
  refine specialize v.reduce v.A.subtype Subtype.val_injective h ?_
  have a : v.A.subtype.mapMatrix (lastTrace (F * G)) = right M.rho := by
    change (lastTrace (F * G)).map v.A.subtype = _
    rw [lastTrace_map,Matrix.map_mul,← e]
    rfl
  let pos := right_pos M.rho_pos
  obtain ⟨T',u⟩ := Images.inverse pos r (powerAt_support pos) _ a
  intro i j
  refine ⟨partner (F * G) T' (read Q (Matrix.single i j 1)),?_⟩
  rw [partner_map,Matrix.map_mul,read_map,single_map]
  exact canonical (S := powerAt pos 0) (T := T'.map v.A.subtype) hc g
    (by rw [← e]; exact (powerAt_support pos).fixed) (by rw [← e]; exact u) (h.acts i j)

end Integral

section Computation

variable {J : Type} {enc : J → Word} {k : J → Type} [∀ j, Field (k j)]
  {e : Index k} {F : ∀ j, Matrix (X × Y) Z (k j)} {G : ∀ j, Matrix Z (X × Y) (k j)}
  {P T : ∀ j, Matrix X X (k j)} {Q : ∀ j, Matrix (X × X) (X × X) (k j)}

theorem Record.read_projection (ops : e.RingOps false (fun _ => True) enc)
    (primal : MatRead enc e F) (active : MatRead enc e P) (h : ∀ j, Record (F j) (G j) (T j) (P j) (Q j)) :
    MatRead enc e Q :=
  Projection.compute ops (Pushed.restricted ops primal active) (fun j => (h j).projected)

variable {L : J → Type} [∀ j, Field (L j)] [∀ j, Fintype (k j)] [∀ j, Fintype (L j)]
  [∀ j, Algebra (k j) (L j)] {f : Index L} {d : ℕ}

/-- The search for residue matrix units reads only the primal flattening.
Its rank and trace correctness come from the matched-cut witness. -/
theorem Record.search_from_primal (h : ∀ j, Record (F j) (G j) (T j) 1 (Q j))
    (ext : Extension.Indexed enc e f) (primal : MatRead enc e F) (bound : Fintype.card X ≤ d)
    (degree : ∀ j, (d^2).factorial ∣ Module.finrank (k j) (L j))
    (large : ∀ j n, 0 < n → n ≤ Fintype.card X → (n : L j) ≠ 0) :
    Nonempty (Pieces.Located enc f (fun j => (Q j).map (algebraMap (k j) (L j))) d) :=
  Record.search_pieces h ext (Record.read_projection ext.ground primal (MatRead.one ext.ground X) h)
    bound degree large

end Computation
end Holant.Oracle.Chart.Transfer
