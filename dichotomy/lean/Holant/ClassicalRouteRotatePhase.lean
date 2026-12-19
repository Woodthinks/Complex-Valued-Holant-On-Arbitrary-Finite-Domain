import Holant.ClassicalRoutePhaseHistory
import Holant.ClassicalRoutePathSegments
import Holant.ClassicalRouteReverse
import Holant.ClassicalRouteLayer

/-! A corrected closed path can be rotated to any layer of its original
stream cycle. The corrected coefficient is cyclically permuted, so its
projective power equation is preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D} {P Q : ∀ x : W.Point, Op (SpaceAt x)}

theorem PhaseHistory.rotate_to_stream (H : Pauli.Physical S) (hf : W.Flat f)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    (hr : W.Recurrent f) (hg : W.Flat g) {x : W.Unregistered f} {M T : Op (SpaceAt x.val)}
    {n e : ℕ} (hn : 0 < n) (h : PhaseHistory W f g P Q x.val x.val M T n)
    (target : Unregistered.Lists hf hs)
    (hcycle : (Unregistered.shiftPerm (he := he) hf hs H hr).SameCycle
      ⟨Unregistered.trace hf hs x,x,rfl⟩ target)
    (hcut : ∀ y : W.Unregistered f, Unregistered.trace hf hs y = target.val →
      ∀ A, CountedTravel W g y.val y.val A n → ∃ c : ℂ,c ≠ 0 ∧ A^e = c • 1) :
    ∃ c : ℂ,c ≠ 0 ∧ T^e = c • 1 := by
  let _ : Finite (Unregistered.Lists hf hs) := Set.finite_range _
  obtain ⟨i,hi⟩ := hcycle.exists_nat_pow_eq
  let k := i%n
  have hk : k ≤ n := Nat.le_of_lt (Nat.mod_lt _ hn)
  have hreturn (j : ℕ) : Unregistered.trace hf hs x (j+n) = Unregistered.trace hf hs x j :=
    (congrFun (h.original.trace_shift (he := he) H hf hs x.property x.property) j).symm
  have hrepeat (q j : ℕ) : Unregistered.trace hf hs x (j+n*q) = Unregistered.trace hf hs x j := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,hreturn,ih]
  have hword (j : ℕ) : Unregistered.trace hf hs x (j+k) = target.val j := by
    have e := Unregistered.shift_apply_pow (he := he) hf hs H hr ⟨Unregistered.trace hf hs x,x,rfl⟩ i j
    rw [hi] at e
    change target.val j = Unregistered.trace hf hs x (j+i) at e
    rw [← Nat.mod_add_div i n,← Nat.add_assoc,hrepeat] at e
    exact e.symm
  have hsize : k+(n-k) = n := Nat.add_sub_of_le hk
  have hsplit : PhaseHistory W f g P Q x.val x.val M T (k+(n-k)) := hsize.symm ▸ h
  obtain ⟨y,A,A',B,B',hA,hB,rfl,rfl⟩ := hsplit.split_at
  have hy : ¬W.hit f y := mt hA.original.hit.mpr x.property
  let y' : W.Unregistered f := ⟨y,hy⟩
  have hY : Unregistered.trace hf hs y' = target.val := by
    rw [hA.original.trace_shift (he := he) H hf hs x.property hy]
    exact funext hword
  have hrot := hB.corrected.append_counted hA.corrected
  rw [Nat.add_comm,hsize] at hrot
  obtain ⟨c,hc,hc'⟩ := hcut y' hY _ hrot
  exact ⟨c,hc,scalar_power_rotate (hA.corrected.flat_proportional hg) hc'⟩

end Holant.Pauli.Sites.Selection
