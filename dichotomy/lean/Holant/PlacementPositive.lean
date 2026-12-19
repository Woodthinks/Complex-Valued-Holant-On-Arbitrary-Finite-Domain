import Holant.PlacementChannel
import Holant.SpecializationChannel
import Holant.ClassicalPhysical

/-! A failed positive test in an entire complex return cone gives a bit-model
reduction, even when the failing point has transcendental entries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Holant.Interpolation Rank Oracle Channel Channel.Register Matrix Specialization Filter
open scoped ComplexOrder MatrixOrder
variable {C D X Y U : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype X] [Fintype Y] [Nonempty D]
variable {B : Bundle C} {S : Set (Gate B D)} {code answer : U → Word}

theorem specialize_return (P : Placement C D X)
    (one : 1 ∈ S) (inh : ∀ c, Nonempty (B.port c)) (h : Common S)
    {R : Op X} (hr : P.Allows S R) :
    ∀ᶠ k in along, P.Allows S (entry k R) := by
  classical
  rw [← P.seen_iff S one inh] at hr
  exact (entry_seen (P.raw_common S h).monoid hr).mono
    fun _ hk => (P.seen_iff S one inh).mp hk

theorem from_density (P : Placement C D X) (Q : Placement C D Y)
    (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (B.port c))
    (h : Common S) (ha : ∀ T ∈ S, OpenCone S B Tᴴ)
    {R : Op (X × Y)} (hr : (P.pair Q).Allows S R)
    (hp : R.PosSemidef) (ht : trace R = 1) (hm : ¬ Matched R) :
    Hard code answer := by
  classical
  obtain ⟨V,rfl⟩ := exists_choi hp
  obtain ⟨m,n,A,B',W,c,he⟩ := normalized_criterion V ht
  have hn : ¬IsProjection W := mt he.mpr hm
  have hw : trace (choi W) = 1 := c.trace.trans ht
  have : Nonempty (Fin m) := by
    by_contra! h0
    simp [Matrix.trace] at hw
  obtain ⟨k,hk,hd,hc,hv⟩ := ((family_compression c).and ((family_failure c.active hn).and
    ((family_choi V).and (specialize_return (P.pair Q) one inh h hr)))).exists
  rw [hc] at hv
  exact from_channel (P := P) (Q := Q) legal s one inh h ha hk (entry_alg k A) hd hv

theorem from_positive (P : Placement C D X) (Q : Placement C D Y)
    (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (B.port c))
    (h : Common S) (ha : ∀ T ∈ S, OpenCone S B Tᴴ)
    {R : Op (X × Y)} (hr : (P.pair Q).Allows S R)
    (hf : ¬ Pauli.Reader.Pass R) : Hard code answer := by
  classical
  unfold Pauli.Reader.Pass at hf
  push Not at hf
  obtain ⟨hp,hz,hm⟩ := hf
  have ht : 0 < trace R :=
    lt_of_le_of_ne hp.trace_nonneg (Ne.symm (mt hp.trace_eq_zero_iff.mp hz))
  apply from_density P Q legal s one inh h ha (R := (trace R)⁻¹ • R)
  · rw [Allows,encode_smul]
    exact OpenCone.smul hr _
  · exact hp.smul (inv_nonneg.mpr ht.le)
  · rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  · exact hm _ (inv_ne_zero ht.ne')

theorem from_nonphysical
    (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (B.port c))
    (h : Common S) (ha : ∀ T ∈ S, OpenCone S B Tᴴ)
    (hf : ¬ Pauli.Physical S) : Hard code answer := by
  by_contra hn
  apply hf
  refine ⟨one,inh,ha,?_⟩
  intro I J _ _ P Q R hr
  exact Classical.byContradiction fun he => hn (from_positive P Q legal s one inh h ha hr he)

end Holant.Cook.Directed.Placement
