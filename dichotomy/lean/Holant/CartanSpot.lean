import Holant.SharedEntire
import Holant.CartanMove
import Holant.CartanMetric
import Holant.CartanSpread

/-! The local data used by the simultaneous choice of tori. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}

abbrev Space (R : ∀ i, Set (Op (K i))) (g : Config K → ℂ) (i : I) :=
  symmetries (R i) (reduced g (one K i))

structure Spot (R : ∀ i, Set (Op (K i))) (g : Config K → ℂ) : Prop where
  one_mem : ∀ i, 1 ∈ R i
  mul : ∀ i, ∀ A ∈ R i, ∀ B ∈ R i, A * B ∈ R i
  log : ∀ i, reduced g (one K i) ∈ R i
  full : ∀ i, (reduced g (one K i)).PosDef
  norm : NormOne g
  shared : ∀ i, (∃ j, j ≠ i) → directions R g i = Shared.shared (directions R g) i
  projects : ∀ i j (h : i ≠ j) N, N ∈ Space R g j →
    project g i j h N ∈ Space R g i ∧
    slot (one K i) (project g i j h N) g =
      slot (one K j) (project g j i h.symm (project g i j h N)) g

namespace Spot
variable (L : Spot R g)

def pushTo (i j : I) : Space R g j →ₗ[ℝ] Space R g i :=
  if h : i ≠ j then
    (((project g i j h).restrictScalars ℝ).comp (Space R g j).subtype).codRestrict
      (Space R g i) (fun x => (L.projects i j h _ x.property).1)
  else 0

theorem push_eq {i j : I} (h : i ≠ j) (x : Space R g j) :
    (L.pushTo i j x).val = project g i j h x.val := by
  rw [pushTo,dite_eq_left h]; rfl

@[simp] theorem push_self (i : I) : L.pushTo i i = 0 := by simp [pushTo]

theorem push_slot {i j : I} (h : i ≠ j) (x : Space R g j) :
    slot (one K i) (L.pushTo i j x) g = slot (one K j) (L.pushTo j i (L.pushTo i j x)) g := by
  rw [L.push_eq h.symm,L.push_eq h]
  exact (L.projects _ _ h _ x.property).2

theorem push_triple (i j : I) (x : Space R g j) :
    L.pushTo i j (L.pushTo j i (L.pushTo i j x)) = L.pushTo i j x := by
  by_cases h : i = j
  · subst j; simp
  apply Subtype.ext
  rw [L.push_eq h]
  exact (project_equal h (L.full i) (L.push_slot h x)).symm

theorem push_dot (i j : I) (x : Space R g j) (y : Space R g i) :
    (metric g (one K i) (R i) (L.full i)).inner (L.pushTo i j x) y =
    (metric g (one K j) (R j) (L.full j)).inner x (L.pushTo j i y) := by
  change (star (slot (one K i) (L.pushTo i j x) g) ⬝ᵥ slot (one K i) y g).re =
    (star (slot (one K j) x g) ⬝ᵥ slot (one K j) (L.pushTo j i y) g).re
  by_cases h : i = j
  · subst j
    have hz : slot (one K i) (0 : Op (K i)) g = 0 := by ext; simp [slot,kernel]
    simp [hz]
  have h : i ≠ j := h
  rw [L.push_eq h,L.push_eq h.symm,metric_symm,← project_dot g h (L.full i),
    ← project_dot g h.symm (L.full j),metric_symm]

end Spot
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


theorem Included.spot [DecidableEq D] [Nonempty D] (h : Included P S U g)
    (H : Physical S) (hn : NormOne g)
    (hf : ∀ i, (reduced g (Change.Bundle.one K i)).PosDef) :
    Spot (fun i => returns (P i) S (U i)) g where
  one_mem i := returns.one (h.gate i)
  mul i _ ha _ hb := returns.mul (h.iso i) ha hb
  log i := h.marginal (single P i) (Along.single U h.iso i)
  full := hf
  norm := hn
  shared i hj := h.shared H hn hf i hj
  projects _ _ hij _ hx :=
    (h.projection H hn hf hij hx).imp_right And.right

end Holant.Pauli.Assembly
