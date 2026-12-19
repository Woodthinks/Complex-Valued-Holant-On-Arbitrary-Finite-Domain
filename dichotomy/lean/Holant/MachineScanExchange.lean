import Holant.MachineScanRemove
import Holant.ChannelFlagScanCenter
import Holant.ChannelFlagScanTest

/-! A matched cut in a valuation ring yields an exchange over the
residue field. Only the primal flattening and the previous active
projection occur in the test. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Field K] [DecidableEq X] [DecidableEq Y]
    {v : Place K} {M : Blocks X Y}
    {F : Matrix (X × Y) Z v.A} {G : Matrix Z (X × Y) v.A}
    {P : Matrix X X v.A} {c : ℂ} {d : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
theorem multiplicity_bound (M : Blocks X Y) (i : Fin M.n) :
    M.b i ≤ Fintype.card X := by
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  rw [← Fintype.card_fin (M.b i)]
  apply le_trans _ (Spectra.frame_bound M.L)
  exact Fintype.card_le_of_injective (fun b : M.B i => (⟨i,a,b⟩ : M.AB))
    (fun _ _ e => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2)

theorem weighted_at {U : View K X} {V : View K Y} (a : At v (U.pair V) M.rho)
    (s : Replay.cut (Good v) M) (hd : Fintype.card X ≤ d)
    (sep : Multiplicity.Distinct K d) :
    At v (U.pair U) (Pieces.normalized M.shared M.b) := by
  apply At.sum
  intro i _
  have hn : M.b i ≠ 0 := by
    intro e
    exact (Transport.pieces M).good i (by rw [e,Nat.cast_zero])
  have h := (Scalar.nat v (M.b i)).good (number sep ((multiplicity_bound M i).trans hd) hn)
  exact (partial_at M a s i (center M a s i)).smul h.inv

theorem kernel (e : M.rho = F.map v.A.subtype * G.map v.A.subtype)
    (hc : c ≠ 0) (g : G.map v.A.subtype = c • (F.map v.A.subtype)ᴴ)
    (hp : P.map v.A.subtype = Transport.support M)
    (s : Replay.cut (Good v) M) (r : Replay.regular (Good v) (right M.rho))
    (hd : Fintype.card X ≤ d) (sep : Multiplicity.Distinct K d) :
    ∃ Q, Projection (Supported (F.map v.reduce) (P.map v.reduce)) Q ∧
      Along v (Pieces.normalized M.shared M.b) Q := by
  let U : View K X := ⟨1,fun _ => 0⟩
  let V : View K Y := ⟨1,fun _ => 0⟩
  have a : At v (U.pair V) M.rho := by
    refine ⟨F*G,?_,stable.mpr (fun _ _ _ => le_rfl)⟩
    exact Matrix.map_mul.trans e.symm
  obtain ⟨T,ht,_⟩ := a.inverse_left s.1
  obtain ⟨W,hw,_⟩ := weighted_at a s hd sep
  exact ⟨_,reduce_matched e hc g hp (T := T) ht (Q := W) hw r, W,hw,rfl⟩

theorem exchange_pair (e : M.rho = F.map v.A.subtype * G.map v.A.subtype)
    (hc : c ≠ 0) (g : G.map v.A.subtype = c • (F.map v.A.subtype)ᴴ)
    (hp : P.map v.A.subtype = Transport.support M)
    (s : Replay.cut (Good v) M) (r : Replay.regular (Good v) (right M.rho))
    (hd : Fintype.card X ≤ d) (sep : Multiplicity.Distinct K d) :
    ∃ Q, Projection (Supported (F.map v.reduce) (P.map v.reduce)) Q ∧
      Along v (Center.exchangeGate M) (Multiplicity.recover d Q) ∧
      Along v (Register.control (MatchedSpace.block M) (MatchedSpace.block M))
        (Multiplicity.recover d Q * Multiplicity.recover d Q) := by
  obtain ⟨Q,p,u⟩ := kernel e hc g hp s r hd sep
  have h := u.recovered sep
  rw [(Transport.pieces M).recovered (complex_distinct v sep)
    (fun i => (multiplicity_bound M i).trans hd)] at h
  refine ⟨Q,p,h,?_⟩
  rw [← Transport.copy_gate,← (Transport.pieces M).swapped]
  exact h.mul h

end Holant.Oracle.Chart.Transfer
