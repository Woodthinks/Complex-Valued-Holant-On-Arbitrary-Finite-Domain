import Holant.ResidueIntrinsicBlock

/-! A comparison on a full cut recovers both factors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}

variable {free : I → Prop} {L : Letters D J k free}
  {x y : (∀ i,D i) → k} {α β : Type}

namespace Block
variable {u : Finset I} (M : Block L s α) (N : Block L u β)

theorem commute (apart : Disjoint s u) (a : α) (b : β) :
    M.tensor a * N.tensor b = N.tensor b * M.tensor a := by
  unfold tensor
  rw [Weyl.kron_mul,Weyl.kron_mul]
  apply congrArg Weyl.kron
  funext i
  by_cases hi : i ∈ s
  · rw [N.away b i (Finset.disjoint_left.mp apart hi),Matrix.mul_one,Matrix.one_mul]
  rw [M.away a i hi,Matrix.one_mul,Matrix.mul_one]

theorem separate (T : TraceLaws L x y) (apart : Disjoint s u) (full : T.Rigid (s ∪ u)) :
    Separated x M.tensor N.tensor := by
  intro a b a' b' e
  unfold tensor at e
  rw [Weyl.kron_mul,Weyl.kron_mul] at e
  have eq := T.rigid_at full (L.valid_mul (N.vrev b') (M.vrev a'))
      (L.valid_mul (M.valid a) (N.valid b)) (A := fun i => M.op a' i * N.op b' i) (by
        intro i
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (M.rev a' i),M.left,Matrix.one_mul,N.left]) (by
        intro i hi
        have hs : i ∉ s := fun h => hi (Finset.mem_union_left _ h)
        have hu : i ∉ u := fun h => hi (Finset.mem_union_right _ h)
        rw [M.away a i hs,M.other a' i hs,N.away b i hu,N.other b' i hu,
          Matrix.one_mul,Matrix.one_mul]) e
  constructor
  · symm
    apply M.unique
    intro i hi
    have hu := Finset.disjoint_left.mp apart hi
    have z := eq i
    rwa [N.away b i hu,N.other b' i hu,Matrix.mul_one,Matrix.one_mul] at z
  symm
  apply N.unique
  intro i hi
  have hs := Finset.disjoint_right.mp apart hi
  have z := eq i
  rwa [M.away a i hs,M.other a' i hs,Matrix.mul_one,Matrix.one_mul] at z

theorem test (T : TraceLaws L x y) (a : α) (b : β)
    {γ : Type} {t : Finset I} (O : Block L t γ) (c : γ) :
    Follows x y ((M.tensor a * N.tensor b) * O.tensor c) := by
  unfold tensor
  rw [Weyl.kron_mul,Weyl.kron_mul]
  exact T.product _ (L.valid_mul (L.valid_mul (M.valid a) (N.valid b)) (O.valid c))

theorem compare (T : TraceLaws L x y) (a a' : α) (b b' : β) :
    Follows x y ((N.flip.tensor b * M.flip.tensor a) * (M.tensor a' * N.tensor b')) := by
  unfold tensor
  rw [Weyl.kron_mul,Weyl.kron_mul,Weyl.kron_mul]
  exact T.product _ (L.valid_mul (L.valid_mul (N.vrev b) (M.vrev a))
    (L.valid_mul (M.valid a') (N.valid b')))

end Block

end Holant.Oracle.Chart.Intrinsic
