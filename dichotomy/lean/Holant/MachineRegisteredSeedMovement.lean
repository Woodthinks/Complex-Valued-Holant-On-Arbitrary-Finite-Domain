import Holant.MachineRegisteredSeedAction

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

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

omit [∀ (k : L), Nonempty (E k)] in
theorem single_eq_iff (i : I) (A : Matrix (D i) (D i) Ω)
    (B : ∀ i,Matrix (D i) (D i) Ω) (a : Ω) :
    Weyl.kron (Function.update (fun k => (1 : Matrix (E k) (E k) Ω)) (number i)
        (h.letterMap i A)) *ᵥ y = a • (Weyl.kron (h.expand B) *ᵥ y) ↔
      Weyl.kron (Function.update (fun j => (1 : Matrix (D j) (D j) Ω)) i A) *ᵥ x =
        a • (Weyl.kron B *ᵥ x) := by
  rw [← h.expand_single,h.expand_eq_iff]

omit [∀ (k : L), Nonempty (E k)] in
theorem exact_eq_iff (i : I) (A : Matrix (D i) (D i) Ω)
    (B : ∀ i,Matrix (D i) (D i) Ω) :
    Weyl.kron (Function.update (fun k => (1 : Matrix (E k) (E k) Ω)) (number i)
        (h.letterMap i A)) *ᵥ y = Weyl.kron (h.expand B) *ᵥ y ↔
      Weyl.kron (Function.update (fun j => (1 : Matrix (D j) (D j) Ω)) i A) *ᵥ x =
        Weyl.kron B *ᵥ x := by
  simpa only [one_smul] using h.single_eq_iff i A B 1

omit [∀ (k : L), Nonempty (E k)] in
theorem transported_iff (i : I) (s : Finset I) (A : Matrix (D i) (D i) Ω) :
    Transported x i s A ↔ Transported y (number i) (s.map number) (h.letterMap i A) := by
  constructor
  · rintro ⟨nz,B,off,eq⟩
    exact ⟨(h.letter_ne i A).mpr nz,h.expand B,h.expand_off off,(h.exact_eq_iff i A B).mpr eq⟩
  · rintro ⟨nz,C,off,eq⟩
    refine ⟨(h.letter_ne i A).mp nz,h.pull C,?_,(h.exact_eq_iff i A (h.pull C)).mp ?_⟩
    · intro j outside
      apply h.pull_off off j
      exact fun mem => outside (Finset.mem_map.mp mem |>.elim fun a ha =>
        number.injective ha.2 ▸ ha.1)
    · have identity : ∀ k,(∀ j,number j ≠ k) → C k = 1 := by
        intro k miss
        exact off k fun mem => (Finset.mem_map.mp mem).elim fun j hj => miss j hj.2
      rw [h.pull_exact identity]
      exact eq

omit [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem pull_action (B : ∀ k,Matrix (E k) (E k) Ω) :
    ∃ c : Ω,Weyl.kron B *ᵥ y = c • (Weyl.kron (h.expand (h.pull B)) *ᵥ y) := by
  have entry (k) : ∃ a : Ω,B k = a • h.expand (h.pull B) k := by
    by_cases used : ∃ j,number j = k
    · obtain ⟨j,rfl⟩ := used
      exact ⟨1,by rw [h.expand_number,pull,h.letter_right,one_smul]⟩
    · let u := Classical.arbitrary (E k)
      have d := h.padding k (not_exists.mp used)
      refine ⟨B k u u,?_⟩
      rw [h.expand_unused _ k (not_exists.mp used)]
      ext a b
      rw [d.elim a u,d.elim b u,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  choose a ha using entry
  exact ⟨∏ k,a k,product_scale (RingHom.id Ω) y B (h.expand (h.pull B)) a ha⟩

include h

omit [∀ (k : L), Nonempty (E k)] in
theorem admissible_up (i : I) (s : Finset I) (adm : Admits x i s) :
    Admits y (number i) (s.map number) := by
  obtain ⟨A,moved,ns⟩ := adm
  exact ⟨_,(h.transported_iff i s A).mp moved,(h.letter_nonscalar i A).mpr ns⟩

theorem admissible_down (faithful : Faithful x free) {i : I} (hi : free i)
    {s : Finset I} {t : Finset L} (inside : ∀ j,number j ∈ t → j ∈ s)
    (adm : Admits y (number i) t) : Admits x i s := by
  obtain ⟨T,⟨_,B,off,eq⟩,ns⟩ := adm
  let A := h.letterPull i T
  have image : h.letterMap i A = T := h.letter_right i T
  have noncentral := (h.letter_nonscalar i A).mp (by rw [image]; exact ns)
  obtain ⟨c,prod⟩ := h.pull_action B
  have moved := (h.single_eq_iff i A (h.pull B) c).mp (by rw [image]; exact eq.trans prod)
  have nz : A ≠ 0 := fun zero => noncentral 0 (by rw [zero,zero_smul])
  have live : c ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at moved
    exact nz (faithful i hi A moved)
  refine ⟨c⁻¹ • A,⟨smul_ne_zero (inv_ne_zero live) nz,h.pull B,?_,?_⟩,
    nonscalar_down (RingHom.id Ω) (inv_ne_zero live) rfl noncentral⟩
  · exact fun j outside => h.pull_off off j (fun mem => outside (inside j mem))
  · rw [single_smul,moved,inv_smul_smul₀ live]

end Gauge
end Holant.Oracle.Chart.Seed
