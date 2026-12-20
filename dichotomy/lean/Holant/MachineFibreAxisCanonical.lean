import Holant.MachineFibreAxisProfile
import Holant.ChannelFlagRetainedInput

/-! Padding a directed reading of a cut profile preserves the retained source on both endpoint embeddings. -/

set_option autoImplicit false
set_option maxHeartbeats 50000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Change Gauge Oracle.Transfer.RegisteredCycle
open scoped Classical

variable {R D : Type} [Fintype R] [DecidableEq R] {Y : R → Type}
    [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (Y i)]
    {k : Type} [Field k] (ν : Descent.Place k)
    {E Z : Type} {z : Config Y → ℂ} {L : ∀ i,Rot (Y i)} {u : ∀ i,Y i → D}

def OrientedPair (T : Change.CutProfile z L u) (p : T.ready.Pairs)
    (M : ∀ b : Bool,Matrix (Y (T.ready.tip p b)) (Y (T.ready.tip p (!b))) ℂ) : Prop :=
  M false = Change.Ready.Retained.moved T.Q (fun i => (L i).val) p ∧
  M true = (M false)ᵀ

theorem OrientedPair.read (T : Change.CutProfile z L u) (p : T.ready.Pairs)
    (M : ∀ b : Bool,Matrix (Y (T.ready.tip p b)) (Y (T.ready.tip p (!b))) ℂ)
    (certificate : OrientedPair T p M) (b : Bool)
    (l : E ≃ Y (T.ready.tip p b)) (r : E ≃ Y (T.ready.tip p (!b))) (N : Matrix E E k)
    (a : Y (T.ready.tip p b) ↪ Z) (j : Y (T.ready.tip p (!b)) ↪ Z)
    (read : FramedReading ν z (fun i => (L i).val) (T.ready.tip p b) (T.ready.tip p (!b)) l r N) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (padPair a j (M b))
      (padPair (l.toEmbedding.trans a) (r.toEmbedding.trans j) N) :=
  directed_profile_read ν T p M certificate.1 certificate.2 b l r N a j read

end Holant.Pauli.Sites.Selection.Plan.Viewed
