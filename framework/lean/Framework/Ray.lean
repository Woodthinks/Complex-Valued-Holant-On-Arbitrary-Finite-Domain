import Framework.Interpolation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Linear reconstruction from the same finite sample in every degree.
The degree support need not contain 1 or be a free semigroup. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Interpolate

variable {X J : Type} {H : ℕ → Submodule ℂ (X → ℂ)}

/-- Products arise from disjoint unions and the empty graph supplies the unit. -/
structure Graded (H : ℕ → Submodule ℂ (X → ℂ)) : Prop where
  unit : 1 ∈ H 0
  mul : ∀ {m n : ℕ} {P Q}, P ∈ H m → Q ∈ H n → P * Q ∈ H (m+n)

theorem Graded.pow (h : Graded H) {r : ℕ} {P : X → ℂ} (hp : P ∈ H r) (n : ℕ) :
    P ^ n ∈ H (r * n) := by
  induction n with
  | zero => simpa using h.unit
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact h.mul ih hp

variable {g u : X}

def Detects (H : ℕ → Submodule ℂ (X → ℂ)) (g u : X) : Prop :=
  ∀ r > 0, ∀ P ∈ H r, P u = 0 → P g = 0

theorem Detects.cross (h : Detects H g u) {r : ℕ} (hr : 0 < r)
    {P Q} (hp : P ∈ H r) (hq : Q ∈ H r) :
    P g * Q u = P u * Q g := by
  have e := h r hr (Q u • P - P u • Q)
    ((H r).sub_mem ((H r).smul_mem _ hp) ((H r).smul_mem _ hq))
    (by simp [mul_comm])
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero,mul_comm (Q u)] using e

def Live (H : ℕ → Submodule ℂ (X → ℂ)) (g : X) (r : ℕ) : Prop :=
  0 < r ∧ ∃ P ∈ H r, P g ≠ 0

def Gap (H : ℕ → Submodule ℂ (X → ℂ)) (g : X) (d : ℕ) : Prop :=
  0 < d ∧ ∃ a, Live H g a ∧ Live H g (a+d)

/-- The positive generator of the difference group divides every live degree. -/
theorem gap_dvd (h : Graded H) {d r : ℕ} (hd : Gap H g d)
    (least : ∀ m, Gap H g m → d ≤ m) (hr : Live H g r) : d ∣ r := by
  obtain ⟨hd,a,⟨ha,A,hA,eA⟩,_,B,hB,eB⟩ := hd
  obtain ⟨hr,P,hP,eP⟩ := hr
  let k := r / d
  have ed : r % d + d * k = r := Nat.mod_add_div r d
  by_contra ne
  have pos : 0 < r % d := Nat.pos_of_ne_zero fun z => ne (Nat.dvd_of_mod_eq_zero z)
  apply (Nat.not_le.mpr (Nat.mod_lt r hd))
  refine least _ ⟨pos, a + (a+d)*k, ⟨by omega,A * B^k,h.mul hA (h.pow hB k),?_⟩,
    by omega,A * (P * A^k),?_,?_⟩
  · simpa using mul_ne_zero eA (pow_ne_zero k eB)
  · rw [show a + (a+d)*k + r%d = a+(r+a*k) by rw [Nat.add_mul]; omega]
    exact h.mul hA (h.mul hP (h.pow hA k))
  · simpa using mul_ne_zero eA (mul_ne_zero eP (pow_ne_zero k eA))

theorem ray (h : Graded H) (hu : Detects H g u) (ex : ∃ r, Live H g r) :
    ∃ α : ℂ, ∀ r > 0, ∀ P ∈ H r, P g = α^r * P u := by
  classical
  have hex : ∃ d, Gap H g d := by
    obtain ⟨r,hr,P,hp,ep⟩ := ex
    exact ⟨r,hr,r,⟨hr,P,hp,ep⟩,by omega,P*P,h.mul hp hp,mul_ne_zero ep ep⟩
  let d := Nat.find hex
  have hd : Gap H g d := Nat.find_spec hex
  have least : ∀ m, Gap H g m → d ≤ m := fun _ e => Nat.find_min' hex e
  obtain ⟨pos,a,⟨ha,A,hA,eA⟩,hb,B,hB,eB⟩ := id hd
  have fA : A u ≠ 0 := mt (hu a ha A hA) eA
  have fB : B u ≠ 0 := mt (hu (a+d) hb B hB) eB
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq (B g * A u / (B u * A g)) pos
  refine ⟨α,fun r hr P hp => ?_⟩
  by_cases z : P g = 0
  · have hh := h.pow hA r
    rw [Nat.mul_comm] at hh
    have E := hu.cross (Nat.mul_pos hr ha) (h.pow hp a) hh
    simp only [Pi.pow_apply,z,zero_pow ha.ne',zero_mul] at E
    have Z := (mul_eq_zero.mp E.symm).resolve_right (pow_ne_zero _ eA)
    have : P u = 0 := by by_contra hn; exact pow_ne_zero _ hn Z
    simp [z,this]
  obtain ⟨k,rfl⟩ := gap_dvd h hd least ⟨hr,P,hp,z⟩
  have hb' := h.pow hB k
  rw [Nat.add_mul,Nat.add_comm] at hb'
  have eq := hu.cross (Nat.add_pos_left hr (a*k)) (h.mul hp (h.pow hA k)) hb'
  simp only [Pi.mul_apply,Pi.pow_apply] at eq
  rw [pow_mul,hα,div_pow,mul_pow,mul_pow]
  field_simp
  linear_combination eq

/-- A different counterexample at every sample would give a single
counterexample on the entire set by taking their product. -/
theorem detector [Fintype J] (h : Graded H) (v : J → X) (ex : ∃ r, Live H g r)
    (hlin : ∀ r > 0, ∃ c : J → ℂ, ∀ P ∈ H r, P g = ∑ j, c j * P (v j)) :
    ∃ j, Detects H g (v j) := by
  classical
  by_contra! bad
  have wins (s : Finset J) : ∃ r > 0, ∃ P ∈ H r, P g ≠ 0 ∧ ∀ j ∈ s, P (v j) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨r,hr,P,hp,ep⟩ := ex
      exact ⟨r,hr,P,hp,ep,by simp⟩
    | @insert i s _ ih =>
      specialize bad i
      unfold Detects at bad
      push Not at bad
      obtain ⟨a,ha,Q,hq,z,e⟩ := bad
      obtain ⟨r,hr,P,hp,ep,m⟩ := ih
      refine ⟨a+r,by omega,Q*P,h.mul hq hp,mul_ne_zero e ep,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp [z]
      · simp [m j hj]
  obtain ⟨r,hr,P,hp,ep,ev⟩ := wins Finset.univ
  exact ep ((fixed (H r) g v).mp (hlin r hr) P hp (fun i => ev i (Finset.mem_univ i)))

/-- Simultaneous linear reconstruction for all numbers of marked occurrences.
The scalar and the selected sample are independent of the degree. -/
theorem one_sample [Fintype J] [Nonempty J] (h : Graded H) (g : X) (v : J → X) :
    (∀ r > 0, ∃ c : J → ℂ, ∀ P ∈ H r, P g = ∑ j, c j * P (v j)) ↔
    ∃ j, ∃ α : ℂ, ∀ r > 0, ∀ P ∈ H r, P g = α^r * P (v j) := by
  classical
  constructor
  · intro hlin
    by_cases ex : ∃ r, Live H g r
    · obtain ⟨j,hj⟩ := detector h v ex hlin
      exact ⟨j,ray h hj ex⟩
    · refine ⟨Classical.arbitrary J,0,fun r hr P hp => ?_⟩
      rw [zero_pow hr.ne',zero_mul]
      exact by_contra fun e => ex ⟨r,hr,P,hp,e⟩
  · rintro ⟨j,α,e⟩ r hr
    exact (fixed (H r) g v).mpr fun P hp ev => by rw [e r hr P hp,ev j,mul_zero]

end Holant.Framework.Interpolate
