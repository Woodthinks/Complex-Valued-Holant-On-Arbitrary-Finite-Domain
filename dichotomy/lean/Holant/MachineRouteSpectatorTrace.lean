import Holant.MachineRoutePoweredTrace

/-! The regrouped terminal observable on a slot separates from its
identity spectator. The spectator contributes a nonzero dimension
factor in the allowed characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Channel ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {X Y K : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field K]

omit [DecidableEq X] [DecidableEq Y] in
theorem partialTrace_reindex (e : Y ≃ X) (A : MapOn X K) :
    partialTrace (A.submatrix (e.prodCongr e) (e.prodCongr e)) =
      (partialTrace A).submatrix e e := by
  ext i j
  exact e.sum_comp (fun k => A (k,e i) (k,e j))

theorem gate_reindex (e : Y ≃ X) (A : MapOn X K) (m : ℕ) :
    gate m (A.submatrix (e.prodCongr e) (e.prodCongr e)) = gate m A := by
  have powers (B : Matrix X X K) : ((B.submatrix e e) ^ m) = (B ^ m).submatrix e e := by
    induction m with
    | zero => simp only [pow_zero,Matrix.submatrix_one_equiv]
    | succ m ih =>
      rw [pow_succ,pow_succ,ih,Matrix.submatrix_mul_equiv _ _ e e e]
  rw [gate,gate,partialTrace_reindex,powers]
  exact e.sum_comp (fun i => ((partialTrace A)^m) i i)

omit [DecidableEq X] [DecidableEq Y] in
theorem trace_alongside (A : MapOn X K) (B : MapOn Y K) :
    (alongside A B).trace = A.trace * B.trace := by
  let e := Mixing.weave X Y X Y
  have t : (alongside A B).trace = (A ⊗ₖ B).trace :=
    e.sum_comp (fun i => (A ⊗ₖ B) i i)
  rw [t,Matrix.trace_kronecker]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem regroup_alongside_conjugation (A B : MapOn X K) (F G : MapOn Y K) :
    let e := (Mixing.weave X Y X Y).symm
    (regroupMap (C (alongside A F) (alongside B G))).submatrix
      (e.prodCongr e) (e.prodCongr e) = alongside (regroupMap (C A B)) (regroupMap (C F G)) := by
  ext ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨⟨p,q⟩,⟨r,s⟩⟩⟩
  change (A (a,f) (i,q) * F (c,h) (k,s)) * (B (p,j) (e,b) * G (r,l) (g,d)) =
    (A (a,f) (i,q) * B (p,j) (e,b)) * (F (c,h) (k,s) * G (r,l) (g,d))
  ring

theorem regroup_gate_alongside_conjugation (A B : MapOn X K) (F G : MapOn Y K) (m : ℕ) :
    gate m (regroupMap (C (alongside A F) (alongside B G))) =
      gate m (regroupMap (C A B)) * gate m (regroupMap (C F G)) := by
  rw [← gate_reindex (Mixing.weave X Y X Y).symm,regroup_alongside_conjugation,gate_product]

omit [DecidableEq X] [DecidableEq Y] in
theorem regroup_alongside_reset (A B : MapOn X K) (F G : MapOn Y K) :
    let e := (Mixing.weave X Y X Y).symm
    (regroupMap (Z (alongside A F) (alongside B G))).submatrix
      (e.prodCongr e) (e.prodCongr e) = alongside (regroupMap (Z A B)) (regroupMap (Z F G)) := by
  ext ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨⟨p,q⟩,⟨r,s⟩⟩⟩
  change (A (a,f) (e,b) * F (c,h) (g,d)) * (B (p,j) (i,q) * G (r,l) (k,s)) *
    (alongside B G).trace⁻¹ =
    (A (a,f) (e,b) * B (p,j) (i,q) * B.trace⁻¹) * (F (c,h) (g,d) * G (r,l) (k,s) * G.trace⁻¹)
  rw [trace_alongside,mul_inv]
  ring

theorem regroup_gate_alongside_reset (A B : MapOn X K) (F G : MapOn Y K) (m : ℕ) :
    gate m (regroupMap (Z (alongside A F) (alongside B G))) =
      gate m (regroupMap (Z A B)) * gate m (regroupMap (Z F G)) := by
  rw [← gate_reindex (Mixing.weave X Y X Y).symm,regroup_alongside_reset,gate_product]

local notation "spectator" => ClassicalSum.Cycle.normalized

theorem normalized_trace : (spectator Y K).trace = (Fintype.card Y : K) * (Fintype.card Y : K)⁻¹ := by
  simp [ClassicalSum.Cycle.normalized,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]

theorem regroup_normalized_partial :
    partialTrace (regroupMap (C (spectator Y K) (spectator Y K))) =
      ((Fintype.card Y : K)⁻¹ ^ 2) • (1 : Matrix (Y × Y) (Y × Y) K) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  let h := (Fintype.card Y : K)⁻¹
  have term (i j : Y) :
      spectator Y K (i,b) (i,d) * spectator Y K (c,j) (a,j) =
      (if i = b ∧ b = d then h else 0) * (if j = a ∧ a = c then h else 0) := by
    change (if i = b ∧ i = d then h else 0) * (if c = j ∧ a = j then h else 0) = _
    have h₁ : (i = b ∧ i = d) ↔ (i = b ∧ b = d) := by
      constructor <;> rintro ⟨rfl,e⟩ <;> exact ⟨rfl,e⟩
    have h₂ : (c = j ∧ a = j) ↔ (j = a ∧ a = c) := by
      constructor
      · rintro ⟨r,t⟩
        exact ⟨t.symm,t.trans r.symm⟩
      rintro ⟨r,t⟩
      exact ⟨t.symm.trans r.symm,r.symm⟩
    simp only [h₁,h₂]
  change (∑ ij : Y × Y, spectator Y K (ij.1,b) (ij.1,d) * spectator Y K (c,ij.2) (a,ij.2)) = _
  simp only [Fintype.sum_prod_type,term,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.mk.injEq]
  rw [← Finset.sum_mul_sum Finset.univ Finset.univ (fun i => if i = b ∧ b = d then h else 0)
    (fun j => if j = a ∧ a = c then h else 0)]
  by_cases hac : a = c <;> by_cases hbd : b = d <;>
    simp [hac,hbd,h,pow_two]

theorem regroup_normalized_gate (m : ℕ) (h : (Fintype.card Y : K) ≠ 0) :
    gate m (regroupMap (C (spectator Y K) (spectator Y K))) ≠ 0 := by
  rw [gate,regroup_normalized_partial,smul_pow,one_pow,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,
    Fintype.card_prod,Nat.cast_mul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero h))) (mul_ne_zero h h)

theorem normalized_reset_eq_conjugation (h : (Fintype.card Y : K) ≠ 0) :
    Z (spectator Y K) (spectator Y K) = C (spectator Y K) (spectator Y K) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,i⟩⟩
  rw [Z,Matrix.of_apply,normalized_trace,mul_inv_cancel₀ h,inv_one,mul_one]
  change (if a = b ∧ c = d then (Fintype.card Y : K)⁻¹ else 0) *
      (if g = i ∧ e = f then (Fintype.card Y : K)⁻¹ else 0) =
    (if a = b ∧ e = f then (Fintype.card Y : K)⁻¹ else 0) *
      (if g = i ∧ c = d then (Fintype.card Y : K)⁻¹ else 0)
  by_cases hab : a = b <;> by_cases hcd : c = d <;> by_cases hef : e = f <;> by_cases hgi : g = i <;>
    simp [hab,hcd,hef,hgi]

inductive DoubledWithSpectator : MapOn X K → MapOn ((X × Y) × (X × Y)) K → Prop where
  | pure (M N : Matrix X X K) : DoubledWithSpectator (C M N)
      (C (alongside (C M N) (spectator Y K)) (alongside (C N M) (spectator Y K)))
  | reset (P Q : Matrix X X K) : DoubledWithSpectator (Z P Q)
      (Z (alongside (C P P) (spectator Y K)) (alongside (C Q Q) (spectator Y K)))

theorem DoubledWithSpectator.powered_nonzero {A : MapOn X K} {T : MapOn ((X × Y) × (X × Y)) K}
    (h : DoubledWithSpectator A T) (m : ℕ) (hy : (Fintype.card Y : K) ≠ 0) :
    gate m (regroupMap T) ≠ 0 ↔ gate m A ≠ 0 := by
  cases h with
  | pure M N =>
    rw [regroup_gate_alongside_conjugation,regroup_conjugation M N,gate_product,
      mul_ne_zero_iff,mul_ne_zero_iff,and_iff_left (regroup_normalized_gate m hy),and_self]
  | reset P Q =>
    rw [regroup_gate_alongside_reset,regroup_reset P Q,gate_product,
      normalized_reset_eq_conjugation hy,mul_ne_zero_iff,mul_ne_zero_iff,
      and_iff_left (regroup_normalized_gate m hy),and_self]

theorem powered_terminal_with_spectators {I J : Type} [Fintype I] [Finite K]
    {Y : I → Type} [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]
    (A : I → MapOn X K) (T : ∀ i, MapOn ((X × Y i) × (X × Y i)) K) (src dst : I → J)
    (P : J → Matrix X X K) (orth : ∀ i j, i ≠ j → P i * P j = 0)
    (step : ∀ i, ∃ M p, Step (P (src i)) (P (dst i)) M (A i) p)
    (display : ∀ i, DoubledWithSpectator (A i) (T i)) (units : ∀ i, (Fintype.card (Y i) : K) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ i,
      gate m (regroupMap (T i)) ≠ 0 ↔ src i = dst i ∧ partialTrace (A i) ≠ 0 := by
  obtain ⟨m,hm,h⟩ := Pauli.Route.detects A src dst P orth step
  exact ⟨m,hm,fun i => ((display i).powered_nonzero m (units i)).trans (h i)⟩

end Holant.Oracle.Chart.Transfer
