import Holant.ChannelFlagGridExtra

/-!
# Changes of basis inside the slots

A product of internal unitary changes leaves all sector projections
and each physical partial exchange unchanged. The coordinate format
therefore records the charts without fixing phases of their columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.PartialGrid

open Matrix Finset Controlled Controlled.Axes Link Pauli Cook.Directed
open scoped Classical Kronecker
variable {J I D : Type} [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I]
    {Y : I → Type} [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]

theorem exchange_commute (R : ∀ i,Channel.Op (Y i)) (s : Finset I) :
    Slot.flipGate (Slot.swap Y s) * (Change.kron R ⊗ₖ Change.kron R) =
      (Change.kron R ⊗ₖ Change.kron R) * Slot.flipGate (Slot.swap Y s) := by
  ext a b
  rw [Slot.flip_mul,Slot.mul_flip]
  simp only [Matrix.kroneckerMap_apply,Change.kron,Matrix.of_apply,Slot.swap,
    Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · simp only [ite_eq_left h,mul_comm]
  simp only [ite_eq_right h]

omit [Fintype D] [DecidableEq D] in
theorem exchange_product (B : Matrix D (Word Y) ℂ) (R : ∀ i,Channel.Op (Y i))
    (hr : ∀ i,(R i)ᴴ * R i = 1) (s : Finset I) :
    Slot.exchange (B * Change.kron R) s = Slot.exchange B s := by
  have h : Change.kron R * (Change.kron R)ᴴ = 1 :=
    mul_eq_one_comm.mp (Change.kron_iso R hr)
  rw [Slot.exchange,Slot.exchange,Matrix.mul_kronecker_mul,← Channel.expand_comp]
  congr 1
  rw [Channel.expand,← exchange_commute,Matrix.mul_assoc,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,
    Matrix.one_kronecker_one,Matrix.mul_one]

def Aligned (a : Word Y ↪ D) (B : Matrix D (Word Y) ℂ) :=
  ∃ R : ∀ i,Channel.Op (Y i), (∀ i,(R i)ᴴ * R i = 1) ∧ B = inc ℂ a * Change.kron R

omit [Fintype D] in
theorem Aligned.direct {a : Word Y ↪ D} : Aligned a (inc ℂ a) :=
  ⟨fun _ => 1,by simp,by rw [Change.kron_one,Matrix.mul_one]⟩

omit [Fintype D] in
theorem Aligned.support {a : Word Y ↪ D} {B : Matrix D (Word Y) ℂ}
    (h : Aligned a B) : B * Bᴴ = extend a 1 := by
  obtain ⟨R,hr,rfl⟩ := h
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Change.kron R),
    mul_eq_one_comm.mp (Change.kron_iso R hr),inc_adjoint,extend,Matrix.one_mul,Matrix.mul_one]

omit [Fintype D] in
theorem Aligned.axis [∀ i,Nonempty (Y i)] {a : Word Y ↪ D} {B : Matrix D (Word Y) ℂ}
    (h : Aligned a B) (i : I) : Slot.exchange B {i} = gate a i ℂ := by
  obtain ⟨R,hr,rfl⟩ := h
  rw [exchange_product _ _ hr,coordinate_exchange]

variable {T : J → I → Type} (e : (Σ j,Word (T j)) ↪ D)
    (m : ∀ j i,T j i → D) (spare : D) [Fintype J] [DecidableEq J]
    [∀ j i,Fintype (T j i)] [∀ j i,DecidableEq (T j i)] [∀ j i,Nonempty (T j i)]
    {α : Type} {A : Replay.Audience α D} {P : Placement α D D}

theorem display_aligned
    (har : ∀ S ∈ A.ctx P,Arithmetic S)
    (hfull : A.double P (Slot.flipGate (Equiv.prodComm D D)))
    {B : ∀ j,Matrix D (Word (T j)) ℂ}
    (hc : ∀ j,Aligned (slot e j) (B j))
    (hp : ∀ j,A.single P (B j * (B j)ᴴ))
    (hs : ∀ j i,A.double P (Slot.exchange (B j) {i})) :
    Display A P (format e m spare) := by
  apply display _ _ _ har hfull
  · intro j
    rw [occupied,← (hc j).support]
    exact hp j
  intro j i
  rw [← (hc j).axis i]
  exact hs j i

end Holant.Channel.Filtration.ReplayOp.PartialGrid
