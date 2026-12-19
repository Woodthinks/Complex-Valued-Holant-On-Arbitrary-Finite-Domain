import Holant.ClassicalInner

/-!
# Equal or orthogonal supports

Positive matched tests prohibit partially overlapping controlled
projections. The same argument applies to Hilbert--Schmidt projectors
onto matrix subalgebras. In the presence of a nonzero common element
the orthogonality alternative disappears.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X]
  [DecidableEq A] [DecidableEq I] [DecidableEq X]
  {E : I → Op A} {M : I → Op X}

omit [DecidableEq X] in
theorem gram_trace (P Q : Op X) :
    gram (pack P) (pack Q) = trace (Pᴴ * Q) := by
  rw [← pack_trace,gram,dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] [Fintype X] in
theorem live_of_ne {P : Op X} (hp : P ≠ 0) : Live (pack P) := by
  by_contra! hn
  unfold Live at hn
  push Not at hn
  exact hp (pack.injective (by rw [map_zero]; exact funext hn))

theorem projective_gram (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (test : Reader.Pass (Reader.controlled E E (fun i j => trace (M i * M j))))
    {i j : I} (hn : trace (M i * M j) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ M j = c • M i := by
  have hl : M i ≠ 0 := by intro he; exact hn (by rw [he,Matrix.zero_mul,Matrix.trace_zero])
  have hi := gram_self_ne (live_of_ne hl)
  have ht (a b : I) : gram (pack (M a)) (pack (M b)) = trace (M a * M b) := by
    rw [gram_trace,(hp a).isHermitian.eq]
  rw [ht] at hi
  have hj : trace (M j * M i) ≠ 0 := by rwa [Matrix.trace_mul_comm]
  have he := minors h h (fun p q => expectation_nonneg (hp p) (hp q)) test hi hj j
  obtain ⟨c,hc,hg⟩ := Gram.proportional (u := pack (M i)) (v := pack (M j)) (live_of_ne hl)
    (by rwa [ht]) (by simpa only [ht] using he)
  exact ⟨c,hc,Matrix.ext fun x y => hg (x,y)⟩

omit [DecidableEq X] in
theorem trace_orthogonal {P Q : Op X} (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hp : P * P = P) (hq : Q * Q = Q) (ht : trace (P * Q) = 0) : P * Q = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_mul,hQ,hP,Matrix.mul_assoc,← Matrix.mul_assoc P P,hp,
    Matrix.trace_mul_comm,Matrix.mul_assoc,hq,ht]

theorem alternatives (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∀ i, M i * M i = M i)
    (test : Reader.Pass (Reader.controlled E E (fun i j => trace (M i * M j))))
    (i j : I) : M i = M j ∨ M i * M j = 0 := by
  by_cases hn : trace (M i * M j) = 0
  · exact Or.inr (trace_orthogonal (hp i).isHermitian.eq (hp j).isHermitian.eq (hs i) (hs j) hn)
  obtain ⟨c,hc,he⟩ := projective_gram h hp test hn
  have ht := hs j
  rw [he,Matrix.smul_mul,Matrix.mul_smul,hs] at ht
  exact Or.inl ((smul_right_injective _ hc ht).symm.trans he.symm)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X}

theorem projection_test (H : Physical S) (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∀ i, M i * M i = M i)
    (hg : (P.pair Q).Allows S (Register.control E M)) (i j : I) :
    M i = M j ∨ M i * M j = 0 :=
  alternatives h hp hs (compare_test H hg hg) i j

theorem projection_constant (H : Physical S) (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∀ i, M i * M i = M i)
    (hg : (P.pair Q).Allows S (Register.control E M))
    (i j : I) {v : X → ℂ} (hn : v ≠ 0) (hi : M i *ᵥ v = v) (hj : M j *ᵥ v = v) :
    M i = M j := by
  apply (projection_test H h hp hs hg i j).resolve_right
  intro hz
  have hv : (M i * M j) *ᵥ v = v := by rw [← Matrix.mulVec_mulVec,hj,hi]
  exact hn (by rw [← hv,hz,Matrix.zero_mulVec])

theorem support_test (H : Physical S) (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (hg : (P.pair Q).Allows S (Register.control E M)) (i j : I) :
    powerAt (hp i) 0 = powerAt (hp j) 0 ∨ powerAt (hp i) 0 * powerAt (hp j) 0 = 0 :=
  projection_test H h (fun i => powerAt_pos (hp i) 0) (fun i => by rw [powerAt_mul,zero_add])
    (powered H h hp hg 0) i j

end Conditional

end Holant.Pauli

