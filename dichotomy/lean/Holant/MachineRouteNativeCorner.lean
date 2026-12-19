import Holant.MachineRouteNativeTrace

/-! Algebraic-closure frames can certify a terminal key over its
finite computing field. The positive exponent comes from periodicity
of the computed key, so the frames need no enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Route

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {X Y I K L : Type} [Fintype X] [Fintype Y] [Field K] [Field L]

theorem Corner.kronecker {A : Matrix X X K} {B : Matrix Y Y K} (h : Corner A) (g : Corner B) :
    Corner (A ⊗ₖ B) := by
  obtain ⟨P,R,hP,hR,hA⟩ := h
  obtain ⟨Q,S,hQ,hS,hB⟩ := g
  refine ⟨P ⊗ₖ Q,R ⊗ₖ S,?_,?_,?_⟩
  · rw [Matrix.trace_kronecker]
    exact mul_ne_zero hP hQ
  · rw [← Matrix.mul_kronecker_mul,hR,hS]
  · rw [← Matrix.mul_kronecker_mul,hA,hB]

theorem Corner.reindex {A : Matrix X X K} (e : Y ≃ X) (h : Corner A) : Corner (A.submatrix e e) := by
  obtain ⟨P,R,hP,hR,hA⟩ := h
  refine ⟨P.submatrix e e,R.submatrix e e,?_,?_,?_⟩
  · exact fun hz => hP ((e.sum_comp (fun i => P i i)).symm.trans hz)
  · rw [Matrix.submatrix_mul_equiv _ _ e e e,hR]
  · rw [Matrix.submatrix_mul_equiv _ _ e e e,hA]

theorem Corner.embed [DecidableEq Y] {A : Matrix Y Y K} (U : Matrix X Y K) (V : Matrix Y X K)
    (h : V * U = 1) (g : Corner A) : Corner (U * A * V) := by
  obtain ⟨P,R,hP,hR,hA⟩ := g
  have comp (A B : Matrix Y Y K) : (U * A * V) * (U * B * V) = U * (A * B) * V := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V U,h,Matrix.one_mul]
  refine ⟨U * P * V,U * R * V,?_,?_,?_⟩
  · rwa [Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]
  · rw [comp,hR]
  · rw [comp,hA]

theorem common_corner_overfield [Finite K] [Fintype I] [DecidableEq X] (j : K →+* L)
    (F : I → Matrix X X K) (h : ∀ i, F i ≠ 0 → Corner ((F i).map j)) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, (F i ^ m).trace ≠ 0 ↔ F i ≠ 0 := by
  obtain ⟨a,b,hab,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => fun i => F i ^ n) (fun _ => Set.mem_univ _)
  refine ⟨b-a,Nat.sub_pos_of_lt hab,fun i => ⟨?_,?_⟩⟩
  · intro hn hz
    exact hn (by rw [hz,zero_pow (Nat.sub_pos_of_lt hab).ne',Matrix.trace_zero])
  intro hn hz
  have hp : ((F i).map j ^ (b-a)).trace ≠ 0 := by
    apply Corner.period (m := a) (h i hn) (Nat.sub_pos_of_lt hab)
    rw [Nat.add_sub_of_le hab.le,← Matrix.map_pow,← Matrix.map_pow,congrFun he i]
  exact hp (by rw [← Matrix.map_pow,← AddMonoidHom.map_trace j,hz,map_zero])

end Holant.Pauli.Route

namespace Holant.Oracle.Chart.Transfer

open Matrix Channel ClassicalSum.Cycle ClassicalSum.Cycle.Transition Pauli.Route
open scoped Classical Kronecker

variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

omit [Fintype Y] in
theorem Doubled.partialTrace_corner {A : MapOn X K} {T : MapOn (X × X) K}
    (h : Doubled A T) (g : Corner (partialTrace A)) : Corner (partialTrace (regroupMap T)) := by
  cases h with
  | pure M N => rw [regroup_conjugation,partial_alongside]; exact g.kronecker g
  | reset P Q => rw [regroup_reset,partial_alongside]; exact g.kronecker g

variable [DecidableEq Y]

theorem partialTrace_regroup_corner_witness (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1)
    (T : MapOn (Y × Y) K) (w : Corner (partialTrace (regroupMap T))) :
    Corner (partialTrace (regroupMap (embeddedMap (between U V) (between V U) T))) := by
  have h₂ : (V ⊗ₖ V) * (U ⊗ₖ U) = 1 := by
    rw [← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]
  rw [regroup_embeddedMap,partialTrace_embeddedMap _ _ h₂]
  exact w.embed _ _ (by rw [← Matrix.transpose_mul,h₂,Matrix.transpose_one])

theorem DoubledWithSpectator.partialTrace_corner {A : MapOn X K} {T : MapOn ((X × Y) × (X × Y)) K}
    (h : DoubledWithSpectator A T) (g : Corner (partialTrace A)) (hy : (Fintype.card Y : K) ≠ 0) :
    Corner (partialTrace (regroupMap T)) := by
  let e := Mixing.weave X Y X Y
  let U := ClassicalSum.Cycle.normalized Y K
  have norm : Corner (partialTrace (regroupMap (C U U))) := by
    rw [regroup_normalized_partial]
    apply Corner.scale _ (pow_ne_zero _ (inv_ne_zero hy))
    refine ⟨1,1,?_,Matrix.one_mul _,Matrix.one_mul _⟩
    rw [Matrix.trace_one,Fintype.card_prod,Nat.cast_mul]
    exact mul_ne_zero hy hy
  have transport (T : MapOn ((X × Y) × (X × Y)) K)
      (h : Corner (partialTrace (T.submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm)))) :
      Corner (partialTrace T) := by
    rw [partialTrace_reindex] at h
    have w := h.reindex e
    simpa only [Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id] using w
  apply transport
  cases h with
  | pure M N =>
    rw [regroup_alongside_conjugation,partial_alongside]
    exact ((Doubled.pure M N).partialTrace_corner g).kronecker norm
  | reset P Q =>
    rw [regroup_alongside_reset,partial_alongside,normalized_reset_eq_conjugation hy]
    exact ((Doubled.reset P Q).partialTrace_corner g).kronecker norm

end Holant.Oracle.Chart.Transfer
