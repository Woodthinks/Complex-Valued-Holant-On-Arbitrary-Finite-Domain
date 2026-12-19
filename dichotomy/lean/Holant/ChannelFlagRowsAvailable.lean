import Holant.ChannelFlagRestart
import Holant.ClassicalArena

/-!
# Inserting the two marginal powers at one edge

The row and the transposed column density act on the same physical
wire. Both powers are computed by wiring actual returns in the given
ambient cone.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Invariant

def incidence (D : Type) (c : C) := spot D (c,false)

def wiring (C D : Type) [Fintype C] [DecidableEq C] :
    Bundle.Match (Assembly.arena (incidence (C := C) D)).bundle (root C) := fun c =>
  { toFun := fun _ => ()
    invFun := fun _ => ⟨⟨c,Finset.mem_univ _⟩,⟨(),rfl⟩⟩
    left_inv := by
      rintro ⟨⟨t,_⟩,⟨u,h⟩⟩
      change t = c at h
      subst t
      rfl
    right_inv := fun _ => rfl }

variable [Nonempty D]

theorem stack_available (H : Physical S) (M : C → Gauge.M D)
    (h : ∀ c, (spot D (c,false)).Allows S (M c)) : Has S (stack M) := by
  have hk := Assembly.kron_gate (P := incidence D) (B := fun _ => D) H M h
  exact OpenCone.relabel hk (wiring C D) (wiring C D)

theorem slot_available (H : Physical S) (a : C) (M : Gauge.M D)
    (h : (spot D (a,false)).Allows S M) : Has S (slot a M) := by
  apply stack_available H
  intro c
  by_cases hc : c = a
  · subst c
    rwa [Function.update_self]
  rw [Function.update_of_ne hc]
  exact Placement.allows_one H.identity H.ports

def row (T : Many.Op C D) (a : C) := Select.rho (flat T) (a,false)
def col (T : Many.Op C D) (a : C) := (Select.rho (flat T) (a,true))ᵀ

omit [DecidableEq D] in
theorem row_pos (T : Many.Op C D) (a : C) : (row T a).PosSemidef := Change.reduced_psd _ _
omit [DecidableEq D] in
theorem col_pos (T : Many.Op C D) (a : C) : (col T a).PosSemidef :=
  (Change.reduced_psd _ _).transpose

omit [Nonempty D] in
theorem Has.flatten (H : Physical S) (h : Has S T) :
    Assembly.Available (spot D) S (flat T) := by
  have k := Input.available H (T := Many.physical T) h
  rw [Assembly.Available] at k ⊢
  exact (show Assembly.array (spot D) (flat T) =
    Assembly.array (Input.position (root C) D) (Input.array (Many.physical T)) from
      by ext x y; rfl).symm ▸ k

theorem Has.row (H : Physical S) (h : Has S T) (a : C) :
    (spot D (a,false)).Allows S (row T a) :=
  (Assembly.single (spot D) (a,false)).marginal (h.flatten H)

theorem Has.col (H : Physical S) (h : Has S T) (a : C) :
    (spot D (a,false)).Allows S (col T a) :=
  (Assembly.single (spot D) (a,true)).marginal (h.flatten H)

theorem Has.power (H : Physical S) (h : Has S T) (a : C) {M : Gauge.M D}
    (hm : M.PosSemidef) (hg : (spot D (a,false)).Allows S M) (s t : ℝ) :
    Has S (slot a (Channel.powerAt hm s) * T * slot a (Channel.powerAt hm t)) :=
  ((slot_available H a _ (H.supported_power _ hg s)).mul h).mul
    (slot_available H a _ (H.supported_power _ hg t))

end Holant.Many.Restart