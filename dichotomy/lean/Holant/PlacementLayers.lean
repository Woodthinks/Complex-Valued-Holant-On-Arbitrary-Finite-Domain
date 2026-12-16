import Holant.PlacementSupply
import Holant.RankDenominators

/-! Padding a one-boundary realization with identity networks on the
other boundary. Each rational correction is implemented by the oracle
machine's exact arithmetic. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Holant.Interpolation Oracle Rank Channel Matrix
open scoped Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {A : Bundle C} {S : Set (Gate A D)} {ε : Bool} {ok : Answer → Prop}

theorem Offers.denominators [Fintype X] [DecidableEq X]
    {e : X ≃ State A D} {R : Submonoid (Mat X)}
    (s : Source (Offers ε ok e) R) : Source (Offers ε ok e) (Rank.denominators R) := by
  refine ⟨s.rule,?_,denominators_common s.field⟩
  apply (FiniteSupply.scale s.eval).restrict
  rintro _ ⟨M,⟨n,hn,hm⟩,rfl⟩
  exact scaled_of_multiple (isAlgebraic_natCast n) (Nat.cast_ne_zero.mpr hn.ne')
    ⟨_,hm,map_smul (Rank.change e) (n : ℂ) M⟩

namespace Placement
variable (P : Placement C D X) [Fintype X] [DecidableEq X] [Nonempty D]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Nonempty D] in
theorem encode_smul (M : Op X) (a : ℂ) : P.encode (a • M) = a • P.encode M := rfl

theorem raw_side (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (b : Bool) (M : Op X) (h : M ∈ P.raw S) :
    side b M ∈ denominators ((P.pair P).ordinary S) := by
  obtain ⟨N,hN,rfl⟩ := h
  rcases hN with rfl|hN
  · rw [← P.encode_one,P.decode_encode]
    have e : side b (1 : Op X) = 1 := by
      cases b <;> simp [side]
    rw [e]
    exact Submonoid.one_mem _
  obtain ⟨n,hn,hid⟩ := identity_multiple P.bundle one inh
  refine ⟨n,hn,Submonoid.subset_closure ?_⟩
  let W := (n:ℂ) • side b (P.decode N)
  refine ⟨(P.pair P).encode W,Or.inr ?_,(P.pair P).decode_encode W⟩
  have he : Shape S P.bundle N := hN
  have ho : Shape S P.bundle ((n:ℂ) • P.encode 1) := by rw [encode_one]; exact hid
  cases b
  · change Shape S _ ((P.pair P).encode ((n:ℂ) • (P.decode N ⊗ₖ (1 : Op X))))
    rw [← Matrix.kronecker_smul,P.encode_pair,encode_decode,encode_smul]
    exact he.together ho
  · change Shape S _ ((P.pair P).encode ((n:ℂ) • ((1 : Op X) ⊗ₖ P.decode N)))
    rw [← Matrix.smul_kronecker,P.encode_pair,encode_decode,encode_smul]
    exact ho.together he

theorem ordinary_side (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (b : Bool) (M : Op X) (h : M ∈ P.ordinary S) :
    side b M ∈ denominators ((P.pair P).ordinary S) := by
  change M ∈ Submonoid.closure (P.raw S) at h
  induction h using Submonoid.closure_induction with
  | mem N hn => exact P.raw_side one inh b _ hn
  | one => exact P.raw_side one inh b _ (P.raw_one S)
  | mul M N _ _ hm hn =>
    rw [side_mul]
    exact Submonoid.mul_mem _ hm hn

end Placement
end Holant.Cook.Directed
