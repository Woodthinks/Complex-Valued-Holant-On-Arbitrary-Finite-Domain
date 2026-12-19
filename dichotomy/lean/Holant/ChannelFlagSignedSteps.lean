import Holant.ChannelFlagNearPower

/-! Strengthened compatible splitting retaining the unitriangular correction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {J K : Type} [Field K] {X : J → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]


namespace Network
variable {N : Network K X} {w : ∀ i, X i → ℝ}

theorem averaged {b : ℕ} (hb : N.Limited b) (hp : b < ringChar K)
    (hf : N.Compatible w) :
    ∃ B : ∀ i, (Matrix (X i) (X i) K)ˣ,
      (∀ i, Near (w i) (B i).val) ∧
      ∀ i j A, N.path i j A →
        Intertwines (w i) (w j) A (B i) (B j) := by
  choose s hs hn hc using fun i => finite_candidates hb w i
  have h₀ (i : J) : Near (w i) (mean (s i)) := by
    apply near_mean
    · intro M hm
      obtain ⟨A,hA,rfl⟩ : M ∈ N.candidates w i := (hs i) ▸ (show M ∈ (s i : Set _) from hm)
      exact transport_near (hf _ _ _ hA) (near_one _)
    intro he
    exact (lt_of_le_of_lt (hc i) hp).not_ge (Nat.le_of_dvd (card_pos.mpr (hn i))
      ((CharP.cast_eq_zero_iff K (ringChar K) _).mp he))
  let B (i : J) := (h₀ i).unit.unit
  refine ⟨B,h₀,?_⟩
  intro i j A h
  have h₁ : (B j).val = transport (w i) (w j) A (mean (s i)) :=
    (transport_candidates hf h hs).symm
  unfold Intertwines
  rw [h₁,follows]
  rfl

end Network
end Holant.Channel.Filtration.Link
