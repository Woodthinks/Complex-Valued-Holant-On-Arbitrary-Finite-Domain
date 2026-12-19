import Holant.ClassicalRoutePeerStream

/-! Actual pure prefixes retain the oriented cycle class of the stream.
The opposite incidence represents the reversed oriented class. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Unregistered

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p)) (hr : W.Recurrent f)

abbrev stream (a : W.Unregistered f) : Lists hf hs := ⟨trace hf hs a,a,rfl⟩

theorem same_cycle_prefix {x y : W.Unregistered f} {n : ℕ}
    {M : Matrix (SpaceAt x.val) (SpaceAt y.val) ℂ} (g : CountedTravel W f x.val y.val M n) :
    (shiftPerm (he := he) hf hs H hr).SameCycle (stream hf hs x) (stream hf hs y) := by
  have eq : (shiftPerm (he := he) hf hs H hr ^ n) (stream hf hs x) = stream hf hs y := by
    apply Subtype.ext
    funext j
    have ep := shift_apply_pow (he := he) hf hs H hr (stream hf hs x) n j
    exact ep.trans ((congrFun (g.trace_shift (he := he) H hf hs x.property y.property) j).symm)
  exact ⟨(n : ℤ),by simpa only [zpow_natCast] using eq⟩

end Holant.Pauli.Sites.Selection.Unregistered
