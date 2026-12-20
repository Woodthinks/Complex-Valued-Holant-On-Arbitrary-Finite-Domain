import Holant.MachineRegisteredSeedTransfer

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

private theorem singleton_scalar {A : Type} [DecidableEq A] [Nonempty A]
    (small : Subsingleton A) (M : Matrix A A Ω) (nz : M ≠ 0) :
    ∃ a : Ω,a ≠ 0 ∧ M = a • (1 : Matrix A A Ω) := by
  let u := Classical.arbitrary A
  have unit : M = M u u • (1 : Matrix A A Ω) := by
    ext i j
    rw [small.elim i u,small.elim j u,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  exact ⟨M u u,fun zero => nz (unit.trans (by rw [zero,zero_smul])),unit⟩

private theorem scalar_pair {A : Type} [Fintype A] [DecidableEq A] {a : Ω} (nz : a ≠ 0) :
    (a⁻¹ • (1 : Matrix A A Ω)) * (a • (1 : Matrix A A Ω)) = 1 := by
  rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,inv_mul_cancel₀ nz,one_smul]

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

include h in
theorem packet_data (faithful : Faithful x free) (invertible : InvertibleLetters x free)
    {m : ℕ} (packets : Packets x free m) (one : 1 ≤ m) :
    InvertibleLetters y valid ∧ Packets y valid m := by
  constructor
  · intro k hk A seen
    by_cases key : ∃ i,number i = k
    · obtain ⟨i,rfl⟩ := key
      have hi := (h.matchFree i).mpr hk
      have found := (h.detected_iff faithful hi (h.letterPull i A)).mpr
        (by rw [h.letter_right]; exact seen)
      obtain ⟨R,pair⟩ := invertible i hi _ found
      have moved := h.letter_inverse i _ R pair
      rw [h.letter_right] at moved
      exact ⟨_,moved⟩
    · obtain ⟨a,nz,rfl⟩ := singleton_scalar (h.padding k (not_exists.mp key)) A seen.1
      exact ⟨a⁻¹ • (1 : Matrix (E k) (E k) Ω),scalar_pair nz⟩
  · intro k hk
    by_cases key : ∃ i,number i = k
    · obtain ⟨i,rfl⟩ := key
      have hi := (h.matchFree i).mpr hk
      obtain ⟨A,α,small,P,all⟩ := packets i hi
      refine ⟨A,α,small,fun a => h.lineMap i (P a),?_⟩
      intro M
      rw [h.projected_exists faithful hi]
      constructor
      · rintro ⟨Z,seen,rfl⟩
        obtain ⟨a,rfl⟩ := (all Z).mp seen
        exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨P a,(all _).mpr ⟨a,rfl⟩,rfl⟩
    · have trivial := h.padding k (not_exists.mp key)
      refine ⟨Unit,inferInstance,by simpa only [Fintype.card_unit] using one,
        fun _ => projector 1 1,?_⟩
      intro M
      constructor
      · rintro ⟨A,R,seen,inv,rfl⟩
        obtain ⟨a,nz,rfl⟩ := singleton_scalar trivial A seen.1
        have dual : R = a⁻¹ • (1 : Matrix (E k) (E k) Ω) :=
          left_inv_eq_right_inv inv (mul_eq_one_comm.mp (scalar_pair nz))
        rw [dual,projector_scale _ _ nz]
        exact ⟨(),rfl⟩
      · rintro ⟨_,rfl⟩
        exact ⟨1,1,⟨one_ne_zero,.inl (Fintype.card_eq_one_iff.mpr
          ⟨Classical.arbitrary _,fun _ => trivial.elim _ _⟩)⟩,one_mul _,rfl⟩

include h in
theorem all_word_data (faithful : Faithful x free)
    (given : ∀ i,free i → LineWords x i free) :
    ∀ k,valid k → LineWords y k valid := by
  intro k hk
  by_cases key : ∃ i,number i = k
  · obtain ⟨i,rfl⟩ := key
    have hi := (h.matchFree i).mpr hk
    exact h.word_data faithful hi (given i hi)
  · intro dim
    exact (dim.not_ge (Fintype.card_le_one_iff_subsingleton.mpr (h.padding k (not_exists.mp key)))).elim

end Gauge
end Holant.Oracle.Chart.Seed
