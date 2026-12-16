import Holant.ChannelLeak
import Holant.ClassicalDeformation
import Holant.RankBasic

/-!
# Controlled weights and matched projections

Two commuting resolutions split a bundle into label pairs. A table acts
by scalars there. The union of classical transition classes can therefore
be selected by a positive-power substitution, and the original table
is invertible on precisely this union.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]


variable [Fintype X] [DecidableEq X]

def controlled (E : I → Op X) (w : I → ℂ) : Op X := ∑ i, w i • E i

variable {E F : I → Op X}

omit [DecidableEq I] in
theorem Resolution.right (e : Resolution E) (w : I → ℂ) (j : I) :
    controlled E w * E j = w j • E j := by
  unfold controlled
  rw [Matrix.sum_mul,Finset.sum_eq_single j]
  · rw [Matrix.smul_mul,e.idem]
  · intro i _ hij
    rw [Matrix.smul_mul,e.orth i j hij,smul_zero]
  · simp

omit [DecidableEq I] in
theorem Resolution.left (e : Resolution E) (w : I → ℂ) (j : I) :
    E j * controlled E w = w j • E j := by
  unfold controlled
  rw [Matrix.mul_sum,Finset.sum_eq_single j]
  · rw [Matrix.mul_smul,e.idem]
  · intro i _ hij
    rw [Matrix.mul_smul,e.orth j i hij.symm,smul_zero]
  · simp

omit [DecidableEq I] in
theorem Resolution.prod (e : Resolution E) (v w : I → ℂ) :
    controlled E v * controlled E w = controlled E (v*w) := by
  change controlled E v * (∑ j, w j • E j) = _
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,e.right,smul_smul,mul_comm,Pi.mul_apply]

omit [DecidableEq I] in
theorem Resolution.one (e : Resolution E) : controlled E 1 = 1 := by
  simp [controlled,e.total]

omit [DecidableEq I] in
theorem Resolution.pow (e : Resolution E) (w : I → ℂ) (n : ℕ) :
    controlled E w ^ n = controlled E (w ^ n) := by
  induction n with
  | zero => simp [e.one]
  | succ n ih => rw [pow_succ,ih,e.prod,pow_succ]

omit [DecidableEq I] in
theorem Resolution.adj_controlled (e : Resolution E) (w : I → ℂ)
    (h : ∀ i, star (w i) = w i) : (controlled E w)ᴴ = controlled E w := by
  simp only [controlled,conjTranspose_sum,conjTranspose_smul,e.adj,h]

omit [DecidableEq I] in
theorem Resolution.hull (e : Resolution E) (w : I → ℂ) (ψ : ℂ →*₀ ℂ) :
    tab (controlled E (ψ ∘ w)) ∈ Interpolation.hull
      (Set.range fun n : ℕ => tab (controlled E w ^ (n+1))) := by
  let V := Set.range fun n : ℕ => w ^ (n+1)
  have hv : ψ ∘ w ∈ Interpolation.hull V := by
    intro p hp
    apply ClassicalSum.powerClosure_of_multiplicative (RingHom.id ℂ) Function.injective_id w ψ p
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hp _ ⟨m,by ext; simp⟩
  refine hull_substitution (f := fun v => tab (controlled E v)) ?_ ?_ hv
  · intro a
    simp only [tab,controlled,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Regular.sum fun i => (Regular.var i).mul (Regular.const _)
  · rintro _ ⟨n,rfl⟩
    exact subset_hull _ ⟨n,congrArg tab (e.pow w (n+1))⟩

def sector (E F : I → Op X) (a : I × I) : Op X := E a.1 * F a.2

structure Joint (E F : I → Op X) : Prop where
  first : Resolution E
  second : Resolution F
  commute : ∀ i j, E i * F j = F j * E i
  present : ∀ i j, E i * F j ≠ 0

omit [DecidableEq I] in
theorem Joint.resolution (h : Joint E F) : Resolution (sector E F) := by
  have orth (a b : I × I) : sector E F a * sector E F b =
      E a.1 * E b.1 * (F a.2 * F b.2) := by
    unfold sector
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (E a.1),← h.commute,
      ← Matrix.mul_assoc,Matrix.mul_assoc]
  refine ⟨fun a => ?_,fun a => ?_,fun a b hab => ?_,fun a => h.present _ _,?_⟩
  · rw [sector,conjTranspose_mul,h.first.adj,h.second.adj,h.commute]
  · rw [orth,h.first.idem,h.second.idem]
    rfl
  · rw [orth]
    by_cases he : a.1 = b.1
    · rw [h.second.orth _ _ (fun he' => hab (Prod.ext he he')),Matrix.mul_zero]
    · rw [h.first.orth _ _ he,Matrix.zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [sector,← Matrix.mul_sum,h.second.total,Matrix.mul_one,h.first.total]

omit [DecidableEq I] in
theorem Joint.flip (h : Joint E F) (a : I × I) :
    sector E F a = F a.2 * E a.1 := h.commute _ _

open scoped Classical

def mark (S : Supply I) (a : I × I) : ℂ := if Rel S a.1 a.2 then 1 else 0

def mask (S : Supply I) (E F : I → Op X) : Op X :=
  controlled (sector E F) (mark S)

variable {S : Supply I}

theorem Joint.mask_adj (h : Joint E F) (S : Supply I) :
    (mask S E F)ᴴ = mask S E F :=
  h.resolution.adj_controlled _ fun a => by simp [mark]

theorem Joint.mask_idem (h : Joint E F) (S : Supply I) :
    mask S E F * mask S E F = mask S E F := by
  unfold mask
  rw [h.resolution.prod]
  congr 1
  funext a
  simp only [Pi.mul_apply,mark]
  split <;> simp

theorem Joint.left_active (h : Joint E F) (S : Supply I) :
    Active E (mask S E F) := by
  refine ⟨h.mask_adj S,h.mask_idem S,fun i => ?_,fun i hi => ?_⟩
  · unfold mask controlled
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,sector,← Matrix.mul_assoc,
      Matrix.mul_assoc (E a.1),← h.commute,← Matrix.mul_assoc]
    by_cases he : i = a.1
    · rw [he]
    · rw [h.first.orth i _ he,h.first.orth _ i (Ne.symm he)]
  · have he := congrArg (fun M => sector E F (i,i) * M) hi
    change sector E F (i,i) * (E i * mask S E F) = sector E F (i,i) * 0 at he
    have he' : sector E F (i,i) * E i = sector E F (i,i) := by
      rw [h.flip,Matrix.mul_assoc,h.first.idem]
    rw [← Matrix.mul_assoc,he',Matrix.mul_zero,mask,h.resolution.left] at he
    exact h.present i i (by simpa [sector,mark,(equiv S).refl i] using he)

theorem Joint.right_active (h : Joint E F) (S : Supply I) :
    Active F (mask S E F) := by
  refine ⟨h.mask_adj S,h.mask_idem S,fun i => ?_,fun i hi => ?_⟩
  · unfold mask controlled
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,sector,← Matrix.mul_assoc,
      ← h.commute,Matrix.mul_assoc,Matrix.mul_assoc (E a.1) (F a.2)]
    by_cases he : i = a.2
    · rw [he]
    · rw [h.second.orth i _ he,h.second.orth _ i (Ne.symm he)]
  · have he := congrArg (fun M => sector E F (i,i) * M) hi
    change sector E F (i,i) * (F i * mask S E F) = sector E F (i,i) * 0 at he
    have he' : sector E F (i,i) * F i = sector E F (i,i) := by
      unfold sector
      rw [Matrix.mul_assoc,h.second.idem]
    rw [← Matrix.mul_assoc,he',Matrix.mul_zero,mask,h.resolution.left] at he
    exact h.present i i (by simpa [sector,mark,(equiv S).refl i] using he)

/-- A return supported on the selected pairs is rigid once it commutes
with the class tests on both coordinates. -/
theorem Joint.rigid (h : Joint E F) {N : Op X}
    (hl : mask S E F * N = mask S E F) (hr : N * mask S E F = N)
    (hf : ∀ i j, ¬ Rel S i j → part E N i j = 0)
    (hg : ∀ i j, ¬ Rel S i j → part F N i j = 0) :
    N = mask S E F := by
  let P := mask S E F
  have off (a b : I × I) (ha : ¬ Rel S a.1 a.2) :
      sector E F a * N * sector E F b = 0 := by
    by_cases hb : Rel S b.1 b.2
    · by_cases hc : Rel S a.1 b.1
      · have hd : ¬ Rel S a.2 b.2 := fun hd => ha
          ((equiv S).trans ((equiv S).trans hc hb) ((equiv S).symm hd))
        rw [sector,h.flip b,← Matrix.mul_assoc,Matrix.mul_assoc (E a.1) (F a.2),
          Matrix.mul_assoc (E a.1) (F a.2 * N)]
        change E a.1 * part F N a.2 b.2 * E b.1 = 0
        rw [hg _ _ hd,Matrix.mul_zero,Matrix.zero_mul]
      · rw [h.flip a,sector,← Matrix.mul_assoc,Matrix.mul_assoc (F a.2) (E a.1),
          Matrix.mul_assoc (F a.2) (E a.1 * N)]
        change F a.2 * part E N a.1 b.1 * F b.2 = 0
        rw [hf _ _ hc,Matrix.mul_zero,Matrix.zero_mul]
    · rw [Matrix.mul_assoc,← hr,Matrix.mul_assoc N,mask,h.resolution.right]
      simp [mark,hb]
  have row (a : I × I) : sector E F a * N = sector E F a * P := by
    by_cases ha : Rel S a.1 a.2
    · have hk : sector E F a * P = sector E F a := by
        rw [show P = mask S E F from rfl,mask,h.resolution.left]
        simp [mark,ha]
      calc
        _ = sector E F a * P * N := congrArg (· * N) hk.symm
        _ = _ := by rw [Matrix.mul_assoc,hl]
    · have h₀ : sector E F a * P = 0 := by
        rw [show P = mask S E F from rfl,mask,h.resolution.left]
        simp [mark,ha]
      rw [h₀,← Matrix.mul_one (sector E F a * N),← h.resolution.total,Matrix.mul_sum]
      exact Finset.sum_eq_zero fun b _ => off a b ha
  have he := congrArg (fun U : I × I → Op X => ∑ a, U a) (funext row)
  simpa only [← Matrix.sum_mul,h.resolution.total,Matrix.one_mul,P] using he

def support : ℂ →*₀ ℂ where
  toFun z := if z = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb]

omit [DecidableEq I] in
theorem Resolution.determine (e : Resolution E) {A B : Op X}
    (h : ∀ i, A * E i = B * E i) : A = B := by
  have he := congrArg (fun U : I → Op X => ∑ i, U i) (funext h)
  simpa only [← Matrix.mul_sum,e.total,Matrix.mul_one] using he

omit [DecidableEq I] in
theorem Resolution.unit (e : Resolution E) {w : I → ℂ} (h : ∀ i, w i ≠ 0) :
    IsUnit (controlled E w) := by
  have h₁ : w * w⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (h i)
  have h₂ : w⁻¹ * w = 1 := funext fun i => inv_mul_cancel₀ (h i)
  exact ⟨⟨controlled E w,controlled E w⁻¹,by rw [e.prod,h₁,e.one],by rw [e.prod,h₂,e.one]⟩,rfl⟩

theorem mark_eq {w : I × I → ℂ} (hw : ∀ i j, w (i,j) ≠ 0 ↔ Rel S i j) :
    mark S = support ∘ w := by
  funext a
  by_cases h : w a = 0
  · have hn : ¬ Rel S a.1 a.2 := fun he => (hw _ _).mpr he h
    simp [mark,support,h,hn]
  · have hn := (hw _ _).mp h
    simp [mark,support,h,hn]

theorem Joint.mask_hull (h : Joint E F) {w : I × I → ℂ}
    (hw : ∀ i j, w (i,j) ≠ 0 ↔ Rel S i j) :
    tab (mask S E F) ∈ hull
      (Set.range fun n : ℕ => tab (controlled (sector E F) w ^ (n+1))) := by
  rw [mask,mark_eq hw]
  exact h.resolution.hull w support

theorem Joint.mask_through (h : Joint E F) {w : I × I → ℂ}
    (hw : ∀ i j, w (i,j) ≠ 0 ↔ Rel S i j) :
    Rank.Through (mask S E F) (controlled (sector E F) w) := by
  let u := fun i => if w i = 0 then 1 else w i
  have hu : ∀ a, u a ≠ 0 := fun a => by unfold u; split <;> simp_all
  unfold Rank.Through
  suffices he : Rank.corner (mask S E F) (controlled (sector E F) w) =
      controlled (sector E F) u from he.symm ▸ h.resolution.unit hu
  apply h.resolution.determine
  intro i
  rw [Rank.corner,mask,mark_eq hw,h.resolution.prod,h.resolution.prod,
    Matrix.add_mul,h.resolution.right,Matrix.sub_mul,Matrix.one_mul,h.resolution.right,
    h.resolution.right]
  by_cases hi : w i = 0 <;> simp [u,support,hi]

end Holant.Channel.Register