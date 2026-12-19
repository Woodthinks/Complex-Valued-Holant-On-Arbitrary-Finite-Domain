import Holant.SharedApplied
import Holant.SharedFaithful

/-! Local action through a product of one-position maps. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


theorem slot_kron (T : ∀ i, Op (K i)) (g : Config K → ℂ) (j : I) :
    slot (one K j) (T j) g = kron (select T {j}) *ᵥ g := by
  funext a
  apply Finset.sum_congr rfl
  intro b _
  change _ = kron (select T {j}) a b * g b
  rw [select_one]
  simp only [kernel,Bundle.eq]
  split_ifs <;> rfl

theorem slot_intertwine (T : ∀ i, Op (K i)) (g : Config K → ℂ) (j : I)
    (M N : Op (K j)) (he : M * T j = T j * N) :
    slot (one K j) M (kron T *ᵥ g) = kron T *ᵥ slot (one K j) N g := by
  let F (A : Op (K j)) := Function.update (fun i => (1 : Op (K i))) j A
  have h (A : Op (K j)) (x : Config K → ℂ) :
      slot (one K j) A x = kron (select (F A) {j}) *ᵥ x := by
    simpa only [F, Function.update_self] using slot_kron (F A) x j
  rw [h,h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,kron_mul,kron_mul]
  congr 2
  funext i
  by_cases e : i = j
  · subst i; simpa [F,select] using he
  simp [select,e]

theorem kron_faithful (T Z : ∀ i, Op (K i)) (hl : ∀ i, Z i * T i = 1)
    (hr : ∀ i, T i * Z i = 1) (g : Config K → ℂ) (i : I)
    (h : (reduced g (one K i)).PosDef) :
    (reduced (kron T *ᵥ g) (one K i)).PosDef := by
  have hZ : kron Z * kron T = 1 := by simp only [kron_mul,hl,kron_one]
  have em (M : Op (K i)) :
      kron Z *ᵥ slot (one K i) M (kron T *ᵥ g) = slot (one K i) (Z i * M * T i) g := by
    rw [← slot_intertwine _ _ _ (Z i * M * T i) _ (by
      rw [Matrix.mul_assoc,hr,Matrix.mul_one]),Matrix.mulVec_mulVec,hZ,Matrix.one_mulVec]
  rw [slot_faithful]
  intro M N e
  have eq := congrArg ((kron Z).mulVec) e
  dsimp only at eq
  rw [em,em] at eq
  have r := (slot_faithful _ _).mp h eq
  have s := congrArg (fun A => T i * A * Z i) r
  simp only [← Matrix.mul_assoc,hr,Matrix.one_mul] at s
  simpa only [Matrix.mul_assoc,hr,Matrix.mul_one] using s

end Holant.Pauli.Change
