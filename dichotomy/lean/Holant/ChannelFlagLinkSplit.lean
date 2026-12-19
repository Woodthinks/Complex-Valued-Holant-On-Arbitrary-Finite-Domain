import Holant.ChannelFlagLinkNet

/-!
# Compatible splittings by projective averaging

The correction is a unitriangular change at each carrier. All links,
including parallel links and loops, then become their leading parts.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

namespace Network

variable {N : Network K X} {w : ∀ i, X i → ℝ}
    {i j : J} {A : Map K (X i) (X j)}

theorem transport_candidates (hf : N.Compatible w) (h : N.path i j A)
    {s : ∀ i, Finset (Matrix (X i) (X i) K)}
    (hs : ∀ i, (s i : Set _) = N.candidates w i) :
    transport (w i) (w j) A (mean (s i)) = mean (s j) := by
  let T := transport (w i) (w j) A
  have hinj : Function.Injective T := Function.LeftInverse.injective
    (show Function.LeftInverse (transport (w j) (w i) A.inv) T from
      transport_inv (hf _ _ _ h))
  have he (i : J) M : M ∈ s i ↔ M ∈ N.candidates w i := by
    rw [← hs]
    rfl
  have e : (s i).image T = s j := by
    ext M
    rw [mem_image,he j]
    constructor
    · rintro ⟨B,hb,rfl⟩
      exact lift_member hf h ((he i _).mp hb)
    · intro hm
      have h' := N.inv h
      refine ⟨_,(he i _).mpr (lift_member hf h' hm),?_⟩
      exact transport_inv (hf _ _ _ h') M
  rw [transport_mean,← e,mean,card_image_of_injective _ hinj,sum_image hinj.injOn]

theorem common_splitting {b : ℕ} (hb : N.Limited b) (hp : b < ringChar K)
    (hf : N.Compatible w) :
    ∃ B : ∀ i, (Matrix (X i) (X i) K)ˣ,
      (∀ i, Triangular.Iso (w i) (w i) (B i)) ∧
      ∀ i j A, N.path i j A →
        (B j).val * A.val * (B i).inv = grade (w i) (w j) A.val := by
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
  refine ⟨B,fun i => Triangular.down_iso (h₀ i).1,?_⟩
  intro i j A h
  have h₁ : (B j).val = transport (w i) (w j) A (mean (s i)) :=
    (transport_candidates hf h hs).symm
  rw [h₁,follows,Matrix.mul_assoc,show mean (s i) * (B i).inv = 1 from (B i).val_inv,
    Matrix.mul_one]

end Network

end Link
end Holant.Channel.Filtration