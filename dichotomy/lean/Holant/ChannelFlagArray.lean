import Holant.ChannelFlagProduct

/-!
# Coefficients of mixed tensors in adapted frames

The two orientations use mutually dual change-of-coordinate matrices.
A nonzero transformed coefficient has a contributing source coefficient.
If both frames are adapted to the same flags, every contribution moves
the signed weight downwards. This works with repeated occurrences too.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K I J : Type} [Field K] {V : J → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

def signed (a : Bool) (u : ℝ) := if a then -u else u

section Single
variable {W : Type} [AddCommGroup W] [Module K W]

def change (a : Bool) (b c : Basis I K W) (i j : I) : K :=
  if a then b.repr (c i) j else c.repr (b j) i

theorem change_self [DecidableEq I] (a : Bool) (b : Basis I K W) (i j : I) :
    change a b b i j = if i = j then 1 else 0 := by
  cases a <;> simp [change,Basis.repr_self,Finsupp.single_apply,eq_comm]

theorem change_comp [Fintype I] (a : Bool) (b c d : Basis I K W) (i j : I) :
    change a b d i j = ∑ k, change a c d i k * change a b c k j := by
  cases a
  · exact (congrArg (fun m => m i j) (d.toMatrix_mul_toMatrix c b)).symm
  · simp only [change,ite_true]
    simp_rw [mul_comm]
    exact (congrArg (fun m => m j i) (b.toMatrix_mul_toMatrix c d)).symm

theorem change_ineq {a : Bool} {b c : Basis I K W} {i j : I} {x : Flag K W}
    (hb : Adapted x b) (hc : Adapted x c) (h : change a b c i j ≠ 0) :
    signed a (x.ht (c i)) ≤ signed a (x.ht (b j)) := by
  cases a
  · exact hc (b j) i h
  · exact neg_le_neg (hb (c i) j h)

end Single

abbrev Frames (K : Type) [Field K] (V : J → Type) [∀ j, AddCommGroup (V j)]
    [∀ j, Module K (V j)] := ∀ j, Basis (Index K (V j)) K (V j)

abbrev Coords (K : Type) [Field K] (V : J → Type) [∀ j, AddCommGroup (V j)]
    [∀ j, Module K (V j)] (p : I → J) := ∀ i, Index K (V (p i))

def Fits (x : Tuple K V) (b : Frames K V) : Prop := ∀ j, Adapted (x j) (b j)

namespace Table

variable [Fintype I] [DecidableEq I] {p : I → J}

def transform (p : I → J) (a : I → Bool) (b c : Frames K V)
    (f : Coords K V p → K) (r : Coords K V p) :=
  ∑ s, (∏ i, change (a i) (b (p i)) (c (p i)) (r i) (s i)) * f s

def weight (p : I → J) (a : I → Bool) (x : Tuple K V)
    (b : Frames K V) (r : Coords K V p) :=
  ∑ i, signed (a i) ((x (p i)).ht (b (p i) (r i)))

variable {a : I → Bool} {b c d : Frames K V} {f : Coords K V p → K} {x : Tuple K V}

theorem id : transform p a b b f = f := by
  funext r
  rw [transform,Finset.sum_eq_single_of_mem r (mem_univ r)]
  · simp [change_self]
  · intro s _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (mem_univ i) (by rw [change_self,ite_eq_right hi.symm])

theorem compose :
    transform p a c d (transform p a b c f) = transform p a b d f := by
  funext r
  simp only [transform,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,← Finset.prod_mul_distrib]
  have h := Fintype.prod_sum (κ := fun i => Index K (V (p i)))
    (fun i k => change (a i) (c (p i)) (d (p i)) (r i) k *
      change (a i) (b (p i)) (c (p i)) k (s i))
  rw [← h]
  simp_rw [← change_comp]

theorem contributing {r : Coords K V p} (h : transform p a b c f r ≠ 0) :
    ∃ s, f s ≠ 0 ∧ ∀ i, change (a i) (b (p i)) (c (p i)) (r i) (s i) ≠ 0 := by
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨s,right_ne_zero_of_mul hs,fun i hi => ?_⟩
  exact hs (mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ i) hi) _)

theorem lowers {r : Coords K V p} (hb : Fits x b) (hc : Fits x c)
    (h : transform p a b c f r ≠ 0) :
    ∃ s, f s ≠ 0 ∧ weight p a x c r ≤ weight p a x b s := by
  obtain ⟨s,hs,hc'⟩ := contributing h
  exact ⟨s,hs,Finset.sum_le_sum fun i _ => change_ineq (hb _) (hc _) (hc' i)⟩

end Table

end Holant.Channel.Filtration
