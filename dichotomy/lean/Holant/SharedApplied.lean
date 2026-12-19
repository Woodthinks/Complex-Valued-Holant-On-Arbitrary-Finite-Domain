import Holant.SharedFirst
import Holant.ChannelLinear
import Holant.ClassicalArena

/-! Multiplication of a physical array by one occupied return. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}

open Interpolation
open Channel.Mixing in
theorem returns.closed [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {Q : Placement C D X} {A : Matrix X Y ℂ} {M : Op Y}
    (h : tab M ∈ cone (tab '' returns Q S A)) : M ∈ returns Q S A := by
  let f : Op Y →ₗ[ℂ] Op X :=
    { toFun := Channel.expand A
      map_add' := by intros; simp [Channel.expand,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp [Channel.expand,Matrix.mul_smul,Matrix.smul_mul] }
  apply Q.closed S
  apply cone_iff_copies.mpr
  intro n
  change tensor n (f M) ∈ _
  rw [← linearCopies_tensor]
  exact linear_transfer f (fun N hn => subset_cone _ ⟨f N,hn,rfl⟩) (cone_iff_copies.mp h n)

variable [DecidableEq D] [Nonempty D]

omit [∀ i, Nonempty (K i)] in
theorem Included.filtered (h : Included P S U g) (H : Physical S)
    (T : ∀ i, Op (K i)) (hT : ∀ i, T i ∈ returns (P i) S (U i)) :
    Included P S U (kron T *ᵥ g) where
  iso := h.iso
  gate := h.gate
  source := by
    let : ∀ i, DecidableEq (B i) := fun i => Classical.decEq _
    let A := kron (fun i => Channel.expand (U i) (T i))
    have ha : (arena P).Allows S A := kron_gate H _ hT
    have he : A * kron U = kron U * kron T := by
      unfold A
      rw [kron_mul,kron_mul]
      congr 1
      funext i
      rw [Channel.expand,Matrix.mul_assoc,h.iso,Matrix.mul_one]
    rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec]
    have hw := (ha.mul h.source.whole).mul (ha.adjoint H.adjoint)
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec] at hw
    exact hw

theorem Included.single_filter (h : Included P S U g) (H : Physical S)
    (j : I) (M : Op (K j)) (hm : M ∈ returns (P j) S (U j)) :
    Included P S U (slot (Change.Bundle.one K j) M g) := by
  let T := Function.update (fun i => (1 : Op (K i))) j M
  have ht : ∀ i, select T {j} i ∈ returns (P i) S (U i) := by
    intro i
    by_cases e : i = j
    · subst i
      simpa [select,T] using hm
    simpa [select,e] using returns.one (h.gate i)
  have he : slot (Change.Bundle.one K j) M g = kron (select T {j}) *ᵥ g := by
    funext a
    apply Finset.sum_congr rfl
    intro b _
    change _ = kron (select T {j}) a b * g b
    rw [select_one]
    simp only [kernel,Change.Bundle.eq,T,Function.update_self]
    split_ifs <;> rfl
  rw [he]
  exact h.filtered H _ ht

end Holant.Pauli.Assembly
