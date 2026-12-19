import Holant.ChannelFlagSpinPull
import Holant.ChannelFlagDiagonal

/-!
# Transport of one-port spectra, projections, and grid exchanges

The chart can be diagonalized in one frame and refined in another.
Only ordinary unitary equalities are required of the transition
matrices. Their entries need not belong to the valuation ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Finset Controlled Pauli Cook.Directed
open scoped Classical Kronecker

variable {C D V k : Type} {I : V → Type} [Field k]
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
    {A : Replay.Audience (Σ u,I u) D} {v : Descent.Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {f h : Physical.Input ℂ D I}

def framed (U : Matrix D D ℂ) (g : Uᴴ * U = 1) : View ℂ D where
  g := ⟨U,Uᴴ,mul_eq_one_comm.mp g,g⟩
  w := 0

variable {U : (Σ u,I u) → Matrix D D ℂ}
    (hu : ∀ p,(U p)ᴴ * U p = 1)

def frames (p : Σ u,I u) := framed (U p) (hu p)

omit [Fintype V] [DecidableEq V] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem pure (p : Σ u,I u) : (frames hu p).Isometry := rfl

omit [Fintype V] [DecidableEq V] [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem opposite (hd : ∀ a b, pin b = ((pin a).1,!(pin a).2) → U b = (U a)ᴴᵀ)
    (a b : Σ u,I u) (he : pin b = ((pin a).1,!(pin a).2)) :
    frames hu b = (frames hu a).dual := by
  apply View.ext
  · exact fun i j => congrFun (congrFun (hd a b he) i) j
  intro i
  exact (neg_zero : -(0 : ℝ) = 0).symm

def M (U : (Σ u,I u) → Matrix D D ℂ) (w : V) :=
  Change.kron (X := fun _ : I w => D) (Y := fun _ : I w => D) (fun i => U ⟨w,i⟩)

variable [Nonempty D]

omit [Fintype V] [DecidableEq V] in
include hu in
theorem spectra {Z : Set ℂ} (he : ∀ w, M U w *ᵥ f w = h w)
    (hl : ∀ w i,Spectra.In Z (Change.reduced (h w) (Local.focus D i))) (w : V) (i : I w) :
    Spectra.In Z (Change.reduced (f w) (Local.focus D i)) := by
  have ht := hl w i
  rw [← he,M,Local.focus,Change.reduced_expand _ (fun j => hu ⟨w,j⟩)] at ht
  change Spectra.In Z (expand (frames hu ⟨w,i⟩).g.val (Change.reduced (f w) (Local.focus D i))) at ht
  rw [← (pure hu ⟨w,i⟩).change] at ht
  intro z hz hn
  apply ht z _ hn
  have e : spectrum ℂ (conj (frames hu ⟨w,i⟩).g (Change.reduced (f w) (Local.focus D i))) =
      spectrum ℂ (Change.reduced (f w) (Local.focus D i)) := spectrum.units_conjugate (u := (frames hu ⟨w,i⟩).g)
  exact e.symm ▸ hz

variable {J : Type} [Fintype J] {E : J → Channel.Op D} {L : Slot.Grid E}

omit [Nonempty D] in
theorem read_grid (p : Σ u,I u) (hs : Conditional.Sectors E)
    (hp : ∀ j, (audience (pure hu) A).single (position D p) (E j))
    (hg : ∀ i, (audience (pure hu) A).double (position D p) (L.gate {i})) :
    (∀ j, A.single (position D p) ((U p * L.V j) * (U p * L.V j)ᴴ)) ∧
      ∀ j i,A.double (position D p) (Slot.exchange (U p * L.V j) {i}) := by
  constructor
  · intro j
    have hh := (single (pure hu) A).mp (hp j)
    rw [(pure hu p).change,← L.supp,expand] at hh
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (L.V j),
      ← Matrix.mul_assoc]
    exact hh
  intro j i
  have hh := (twice (pure hu) A).mp (individual hs hp hg j i)
  rw [((pure hu p).pair (pure hu p)).change] at hh
  change A.double _ (expand (U p ⊗ₖ U p) (Slot.exchange (L.V j) {i})) at hh
  rwa [Slot.exchange,expand_comp,← Matrix.mul_kronecker_mul] at hh

end Holant.Channel.Filtration.ReplayOp.Spin
