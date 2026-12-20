import Holant.MachineFibreAxisPair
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

set_option maxHeartbeats 50000 in
theorem directed_profile_read (T : Change.CutProfile z L u) (p : T.ready.Pairs)
    (M : ∀ b : Bool,Matrix (Y (T.ready.tip p b)) (Y (T.ready.tip p (!b))) ℂ)
    (first : M false = Change.Ready.Retained.moved T.Q (fun i => (L i).val) p)
    (last : M true = (M false)ᵀ) (b : Bool)
    (l : E ≃ Y (T.ready.tip p b)) (r : E ≃ Y (T.ready.tip p (!b))) (N : Matrix E E k)
    (a : Y (T.ready.tip p b) ↪ Z) (j : Y (T.ready.tip p (!b)) ↪ Z)
    (read : FramedReading ν z (fun i => (L i).val) (T.ready.tip p b) (T.ready.tip p (!b)) l r N) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (padPair a j (M b))
      (padPair (l.toEmbedding.trans a) (r.toEmbedding.trans j) N) := by
  have core := directed_frame_read ν z (fun i => (L i).val) T.c T.z T.nz T.ready T.Q p
    M first last b l r N read
  have lift := read_padded_matrix (l.toEmbedding.trans a) (r.toEmbedding.trans j) core
  rw [padPair_retype] at lift
  exact lift

end Holant.Pauli.Sites.Selection.Plan.Viewed
