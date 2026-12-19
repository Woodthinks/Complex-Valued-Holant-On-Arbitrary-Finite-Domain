import Holant.ClassicalSlotSwap

/-!
# Exchange on a family of slots

On an arbitrary finite set of slots, exchanges commute. Their
products implement exchange on every subset, with the empty
exchange interpreted as the identity on the support.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Change

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]

def swap (T : I → Type) (s : Finset I) : Equiv.Perm (Config T × Config T) :=
  Equiv.mk
    (fun x => (fun i => if i ∈ s then x.2 i else x.1 i,
               fun i => if i ∈ s then x.1 i else x.2 i))
    (fun x => (fun i => if i ∈ s then x.2 i else x.1 i,
               fun i => if i ∈ s then x.1 i else x.2 i))
    (by intro x; ext i <;> by_cases hi : i ∈ s <;> simp [hi])
    (by intro x; ext i <;> by_cases hi : i ∈ s <;> simp [hi])

def exchange (V : Matrix X (Config T) ℂ) (s : Finset I) : Op (X × X) :=
  expand (V ⊗ₖ V) (flipGate (swap T s))

omit [Fintype X] [∀ i, Nonempty (T i)] in
theorem exchange_empty (V : Matrix X (Config T) ℂ) :
    exchange V ∅ = (V * Vᴴ) ⊗ₖ (V * Vᴴ) := by
  have e : flipGate (swap T ∅) = 1 := by
    ext a b
    simp [flipGate,swap,Matrix.one_apply]
  rw [exchange,e,expand,Matrix.mul_one,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]

omit [∀ i, Nonempty (T i)] in
theorem exchange_all [DecidableEq X] (V : Matrix X (Config T) ℂ) :
    exchange V Finset.univ = flipGate (Equiv.prodComm X X) * ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) := by
  have e : flipGate (swap T Finset.univ) = flipGate (Equiv.prodComm _ _) := by
    ext a b
    simp [flipGate,swap,Equiv.prodComm_apply]
    rfl
  rw [exchange,e,expand,← commute,Matrix.mul_assoc,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

omit [∀ i, Nonempty (T i)] in
theorem exchange_union {V : Matrix X (Config T) ℂ} (h : Vᴴ * V = 1)
    {s t : Finset I} (hs : Disjoint s t) :
    exchange V (s ∪ t) = exchange V s * exchange V t := by
  have hh : (V ⊗ₖ V)ᴴ * (V ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]
  rw [exchange,exchange,exchange,expand_mul hh,flip_flip]
  congr 2
  ext a i <;> by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;>
    simp [swap,hi,hj] <;> exact (Finset.disjoint_left.mp hs hi hj).elim

omit [∀ i, Nonempty (T i)] in
theorem exchange_square {V : Matrix X (Config T) ℂ} (h : Vᴴ * V = 1) (s : Finset I) :
    exchange V s * exchange V s = (V * Vᴴ) ⊗ₖ (V * Vᴴ) := by
  have hh : (V ⊗ₖ V)ᴴ * (V ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]
  rw [← exchange_empty,exchange,exchange,expand_mul hh,flip_flip]
  congr 2
  ext a i <;> by_cases hi : i ∈ s <;> simp [swap,hi]

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype X] [∀ i, Nonempty (T i)] in
theorem exchange_view (V : Matrix X (Config T) ℂ)
    {s : Finset I} (a : Bundle T s A) (b : Bundle T sᶜ B) :
    let U := V.submatrix id (a.split b rfl).symm
    exchange V s = expand (U ⊗ₖ U) (flipGate (swapLeft A B)) := by
  let e := a.split b rfl
  let u := e.prodCongr e
  let U := V.submatrix id e.symm
  have h1 (x y : Config T) : e (fun i => if i ∈ s then y i else x i) =
      (a.read y,b.read x) := by
    refine Prod.ext ((a.eq _ _).mpr fun i hi => ite_eq_left hi)
      ((b.eq _ _).mpr fun i hi => ite_eq_right (by simpa using hi))
  have h2 : flipGate (swap T s) = (flipGate (swapLeft A B)).submatrix u u := by
    ext ⟨x,y⟩ ⟨p,q⟩
    have he : u (swap T s (x,y)) = swapLeft A B (u (x,y)) :=
      Prod.ext (h1 x y) (h1 y x)
    simp only [Matrix.submatrix_apply,flipGate,Matrix.of_apply,← he,u.injective.eq_iff]
  have hh : V ⊗ₖ V = (U ⊗ₖ U).submatrix id u := by
    ext ⟨x,y⟩ ⟨p,q⟩
    change V x p * V y q = V x (e.symm (e p)) * V y (e.symm (e q))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change exchange V s = expand (U ⊗ₖ U) _
  rw [exchange,h2,hh,expand,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,expand]

abbrev rest (T : I → Type) (i : I) := Slice T ({i}ᶜ)

def separate (T : I → Type) [∀ i, Nonempty (T i)] (i : I) :
    Config T ≃ T i × rest T i :=
  (Bundle.one T i).split (Bundle.view T {i}ᶜ) rfl

def chart (V : Matrix X (Config T) ℂ) (i : I) :
    Matrix X (T i × rest T i) ℂ := V.submatrix id (separate T i).symm

omit [Fintype X] in
theorem exchange_chart (V : Matrix X (Config T) ℂ) (i : I) :
    exchange V {i} = expand (chart V i ⊗ₖ chart V i) (flipGate (swapLeft (T i) (rest T i))) :=
  exchange_view V (Bundle.one T i) (Bundle.view T {i}ᶜ)

omit [Fintype X] [∀ i, DecidableEq (T i)] in
theorem chart_support (V : Matrix X (Config T) ℂ) (i : I) :
    chart V i * (chart V i)ᴴ = V * Vᴴ := by
  rw [chart,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

omit [∀ i, Fintype (T i)] in
theorem chart_iso {V : Matrix X (Config T) ℂ} (h : Vᴴ * V = 1) (i : I) :
    (chart V i)ᴴ * chart V i = 1 := by
  rw [chart,Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,h]
  ext a b
  simp [Matrix.one_apply]

end Slot

end Holant.Pauli

