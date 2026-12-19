import Holant.MachineCutSelect

/-!
# Boundedly many unidentified labels

The machine can use one fixed number of matrix slots even if the
number of actual labels depends on the input. A zero slot represents
an unused label. Deleting precisely those slots recovers the given
geometric projections up to permutation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Cut
open scoped Kronecker

variable {I J H k : Type} [Fintype I] [Fintype J] [Fintype H] [Field k]
  {P : I → Matrix H H k} {Q : J → Matrix H H k}

structure Padded (P : I → Matrix H H k) : Prop where
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0

theorem pad (hp : Cut P) (n : Fintype.card I ≤ Fintype.card J) :
    ∃ Q : J → Matrix H H k, Padded Q ∧ copy P = copy Q := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le n
  let R : J → Matrix H H k := Function.extend e P (fun _ => 0)
  have extra (j : J) (h : j ∉ Set.range e) : R j = 0 :=
    Function.extend_apply' _ _ _ h
  have old (i : I) : R (e i) = P i := e.injective.extend_apply _ _ i
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [old,hp.idem]
    rw [extra j h,Matrix.zero_mul]
  · intro j j' h
    by_cases v : j ∈ Set.range e
    · by_cases w : j' ∈ Set.range e
      · obtain ⟨i,rfl⟩ := v
        obtain ⟨i',rfl⟩ := w
        rw [old,old,hp.orth _ _ (fun he => h (congrArg e he))]
      rw [extra j' w,Matrix.mul_zero]
    rw [extra j v,Matrix.zero_mul]
  · exact Fintype.sum_of_injective e e.injective _ _
      (fun j hj => by rw [extra j hj,Matrix.zero_kronecker])
      (fun i => by rw [old])

abbrev Used (P : I → Matrix H H k) := {i : I // P i ≠ 0}

omit [Fintype I] in
theorem Padded.used (hp : Padded P) : Cut (fun i : Used P => P i.val) :=
  ⟨fun i => hp.idem i,fun i j h => hp.orth i j (fun e => h (Subtype.ext e)),fun i => i.property⟩

omit [Fintype H] in
theorem without_zeros [DecidablePred (fun i => P i ≠ 0)] :
    copy (fun i : Used P => P i.val) = copy P := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro i hi
  have z : P i = 0 := by
    by_contra hn
    exact hi ⟨⟨i,hn⟩,rfl⟩
  rw [z,Matrix.zero_kronecker]

variable [DecidableEq H]

omit [Fintype I] in
theorem Padded.lifted {r : Type} [Field r] (u : k →+* r) (hp : Padded P) :
    Padded (fun i => u.mapMatrix (P i)) := by
  constructor
  · intro i
    rw [← map_mul,hp.idem]
  · intro i j ne
    rw [← map_mul,hp.orth _ _ ne,map_zero]

theorem Padded.matching {r : Type} [Field r] (u : k →+* r)
    [DecidablePred (fun i => P i ≠ 0)] (hp : Padded P)
    {D : J → Matrix H H r} (hd : Cut D) (h : u.mapMatrix (copy P) = copy D) :
    ∃ s : Used P ≃ J, ∀ i, u.mapMatrix (P i.val) = D (s i) := by
  apply unique (mapped u hp.used) hd
  rw [← copy_map,without_zeros,h]

end Holant.Oracle.Chart.Cut
