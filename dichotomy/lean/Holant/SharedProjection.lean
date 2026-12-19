import Holant.SharedLocal
import Holant.SharedDot
import Holant.SharedTangent
import Holant.SharedShift

/-! A push is the orthogonal projection into the intersection. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]


variable [∀ i, DecidableEq (B i)]

def project (f : Config B → ℂ) (i j : I) (hne : i ≠ j) :=
  push (reduced f ((one B i).pair (one B j) (by simpa using hne) rfl))

theorem project_dot (f : Config B → ℂ) {i j : I} (h : i ≠ j)
    (hf : (reduced f (one B i)).PosDef) (M : Op (B i)) (N : Op (B j)) :
    star (slot (one B i) M f) ⬝ᵥ slot (one B j) N f =
      star (slot (one B i) M f) ⬝ᵥ slot (one B i) (project f i j h N) f :=
  push_dot _ _ _ _ rfl hf M N

set_option maxHeartbeats 700000 in
theorem project_equal {f : Config B → ℂ} {i j : I} (h : i ≠ j)
    (hf : (reduced f (one B i)).PosDef) {M : Op (B i)} {N : Op (B j)}
    (he : slot (one B i) M f = slot (one B j) N f) :
    M = project f i j h N := by
  let A := one B i
  let D := project f i j h N
  have hr := project_dot f h hf (M - D) N
  rw [← he,← sub_eq_zero,← dotProduct_sub,← slot_sub] at hr
  have hz : slot A (M-D) f = 0 := dotProduct_star_self_eq_zero.mp hr
  rw [slot_sub] at hz
  exact (slot_faithful A f).mp hf (sub_eq_zero.mp hz)

end Holant.Pauli.Change

namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}


variable [DecidableEq D] [Nonempty D]

set_option maxHeartbeats 600000 in
theorem Included.projection (h : Included P S U g) (H : Physical S)
    (hn : NormOne g) (hf : ∀ i, (reduced g (Change.Bundle.one K i)).PosDef)
    {i j : I} (hij : i ≠ j)
    {N : Op (K j)} (hN : N ∈ symmetries (returns (P j) S (U j)) (reduced g (Change.Bundle.one K j))) :
    let A := project g i j hij N
    let T := project g j i hij.symm A
    A ∈ symmetries (returns (P i) S (U i)) (reduced g (Change.Bundle.one K i)) ∧
    T ∈ symmetries (returns (P j) S (U j)) (reduced g (Change.Bundle.one K j)) ∧
    slot (Change.Bundle.one K i) A g = slot (Change.Bundle.one K j) T g := by
  let X := Change.Bundle.one K i
  let Y := Change.Bundle.one K j
  have hd : Disjoint ({i} : Finset I) {j} := by simpa using hij
  have hm : Matched (reduced g (X.pair Y hd rfl)) := by
    obtain ⟨M,he,_⟩ := h.cut H hn Y (j := i) (by simpa using hij)
    refine ⟨M,he.trans ?_⟩
    exact (show ∀ (u : Finset I) (e : u = {i} ∪ {j}),
      reduced g (X.pair Y hd e) = reduced g (X.pair Y hd rfl) from
      fun u e => by subst u; rfl) _ (by simp)
  obtain ⟨hm1,hm2,hm3⟩ := hN
  let A := project g i j hij N
  obtain ⟨ha,T,ht,he⟩ := push_matches X Y hd rfl g (hf i) (hf j) hm hm2 hm3
  have ht' : T = project g j i hij.symm A := project_equal hij.symm (hf j) he.symm
  have hh := h.push_tangent H i j hij (hf i) hm1
  dsimp only
  change A ∈ _ ∧ project g j i hij.symm A ∈ _ ∧ slot X A g = slot Y (project g j i hij.symm A) g
  rw [← ht']
  exact ⟨⟨hh,ha,slot_central X Y g hd ha ht he⟩,
    ⟨ht'.symm ▸ h.push_tangent H j i hij.symm (hf j) hh,ht,slot_central Y X g hd.symm ht ha he.symm⟩,he⟩

end Holant.Pauli.Assembly
