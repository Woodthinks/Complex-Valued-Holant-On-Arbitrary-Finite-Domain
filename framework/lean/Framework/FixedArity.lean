import Framework.FixedTranslation
import Framework.OddAlphabet

/-! Universality at fixed arity, including arity three. Here block k r is the ceiling of k/r for positive k and r. All weights act over the complex numbers, on an arbitrary finite target set of sufficient size. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing


variable {D Q : Type} [Fintype D] [Fintype Q] [Nonempty D] [DecidableEq D] [DecidableEq Q]
variable (F : Alphabet D) (k r : ℕ)

def book (h : 3≤r) (w : ∀ i, F.arity i ≤ k) : Recipes (m := block k r) (r := r) F :=
  fun i => divide (block_pos _ _) (by
    cases i with
    | some i => exact (w i).trans (capacity k (by omega))
    | none =>
      have b : r ≤ r*block k r := Nat.le_mul_of_pos_right _ (block_pos k r)
      exact (show 2≤r by omega).trans b)

def threshold (d k r : ℕ) := 2*∑ j ∈ Finset.range (block k r+1), d^j

structure Translation (K : Alphabet Q) : Prop where
  structural : FixedLift.Protected r K
  real : FixedLift.RealMenu F → FixedLift.RealMenu K
  larger : ∃ N : ℕ, ∀ G : Instance F, Holant.partition G=0 ∨
    ∃ (H : Instance K) (c : ℕ), H.size ≤ N*G.size ∧ c ≤ H.size ∧
      Holant.partition G=Holant.partition H/(2:ℂ)^c
  smaller : ∀ H : Instance K, Holant.partition H=0 ∨
    ∃ (G : Instance F) (n c t : ℕ), G.size ≤ block k r*H.size ∧ n+c ≤ H.size ∧ t ≤ H.size ∧
      Holant.partition H=(Fintype.card Q : ℂ)^n * ((2:ℂ)^c *
        ((Fintype.card (Word D (block k r)) : ℂ)^t * Holant.partition G))

theorem universal (h : 3≤r) (w : ∀ i, F.arity i ≤ k)
    (q : threshold (Fintype.card D) k r ≤ Fintype.card Q) :
    ∃ K : Alphabet Q, Translation F k r K := by
  have b : 2*Fintype.card (Word D (block k r))+2 ≤ Fintype.card Q := by
    rw [threshold,← card] at q
    omega
  let s := book F k r h w
  let e := OddLift.coordinates b
  exact ⟨packed F s e,shape F s e h (block_pos _ _),stays_real F s e,
    forward F s e h (block_pos _ _),reverse F s e (block_pos _ _)⟩

theorem ternaries (w : ∀ i, F.arity i ≤ k)
    (q : threshold (Fintype.card D) k 3 ≤ Fintype.card Q) :
    ∃ K : Alphabet Q, Translation F k 3 K := universal F k _ le_rfl w q

end Holant.Framework.Packing
