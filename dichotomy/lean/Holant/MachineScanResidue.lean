import Holant.MachineScanPartner

/-! Specialization of the matched-cut certificate. The integral lift
of the inverse on the right support removes the need to lift arbitrary
solution vectors of a linear system. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Field K] [DecidableEq X] [DecidableEq Y]
    {v : Place K} {M : Blocks X Y}
    {F : Matrix (X × Y) Z v.A} {G : Matrix Z (X × Y) v.A}
    {P T : Matrix X X v.A} {Q : Matrix (X × X) (X × X) v.A}
    {c : ℂ}

theorem reduce_matched
    (e : M.rho = F.map v.A.subtype * G.map v.A.subtype)
    (hc : c ≠ 0) (g : G.map v.A.subtype = c • (F.map v.A.subtype)ᴴ)
    (hp : P.map v.A.subtype = Transport.support M)
    (ht : T.map v.A.subtype = Transport.reciprocal M)
    (hq : Q.map v.A.subtype = Pieces.normalized M.shared M.b)
    (r : Replay.regular (Good v) (right M.rho)) :
    Projection (Supported (F.map v.reduce) (P.map v.reduce)) (Q.map v.reduce) := by
  have h : Record (F.map v.A.subtype) (G.map v.A.subtype) (T.map v.A.subtype)
      (P.map v.A.subtype) (Q.map v.A.subtype) := by
    rw [hp,ht,hq]
    exact matched M e (fun _ _ => ideal hc g)
  apply Record.projected
  refine specialize v.reduce v.A.subtype Subtype.val_injective h ?_
  have a : v.A.subtype.mapMatrix (lastTrace (F * G)) = right M.rho := by
    change (lastTrace (F * G)).map v.A.subtype = _
    rw [lastTrace_map,Matrix.map_mul,← e]
    rfl
  have pos := right_pos M.rho_pos
  have p := powerAt_support pos
  obtain ⟨T',u⟩ := Images.inverse pos r p _ a
  have z := p.fixed
  intro i j
  refine ⟨partner (F * G) T' (read Q (Matrix.single i j 1)),?_⟩
  rw [partner_map,Matrix.map_mul,read_map,single_map]
  exact canonical (S := powerAt pos 0) (T := T'.map v.A.subtype) hc g
    (by rw [← e]; exact z) (by rw [← e]; exact u) (h.acts i j)

end Holant.Oracle.Chart.Transfer
