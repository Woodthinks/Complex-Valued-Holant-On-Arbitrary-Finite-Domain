import Holant.ClassicalLink

/-!
# Flatness as a consequence of the actual Pauli register

Testing the shifted coefficient table uses only paired copies of
the line equality and an available density. It yields flatness for
every positive definite registered marginal, including positions
that receive their registration from another vertex.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

variable {C D X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype G] [AddCommGroup G]

namespace Projective

variable (T : Projective X G)

theorem shifted (R : Op X) (s t : G) :
    Complex.normSq (trace (R * (T.U s * T.U t))) = T.weight R (s+t) := by
  obtain ⟨c,_,hc⟩ := T.closed s t
  have hu : (T.U s * T.U t)ᴴ * (T.U s * T.U t) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (T.U s)ᴴ,T.unit,
      Matrix.one_mul,T.unit]
  rw [hc,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,T.unit] at hu
  have hn : Complex.normSq c = 1 := by
    have he : star c * c = 1 :=
      smul_left_injective ℂ (show (1 : Op X) ≠ 0 from one_ne_zero) (hu.trans (one_smul _ _).symm)
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,Complex.ofReal_one,mul_comm]
    exact he
  rw [hc,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.normSq_mul,hn,one_mul,weight]

theorem shifted_value (R : Op X) (s t : G) :
    trace ((T.lineProjector s ⊗ₖ T.lineProjector t) * Link.state R) =
      (Fintype.card X : ℂ)⁻¹ ^ 2 * (T.weight R (s+t) : ℂ) := by
  rw [lineProjector,lineProjector,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,pow_two,Link.value,T.shifted]

end Projective

namespace Physical

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {A : Bundle C} {S : Set (Gate A D)} {P : Placement C D X}
  (H : Physical S) (T : Projective X G)

include H in
theorem shifted_gate
    (h : ((matrices P).pair (matrices P)).Allows S
      (Register.control T.lineProjector T.lineProjector))
    {R : Op X} (hr : P.Allows S R) :
    ((matrices P).pair (matrices P)).Allows S
      (Reader.controlled T.lineProjector T.lineProjector
        (fun s t => T.weight R (s+t))) := by
  let Γ := H.returns P
  let a := operator X
  have hg : Register.control T.lineProjector T.lineProjector ∈ Γ.gates (a.pair a) := h
  have hd : R ∈ Γ.gates (tag X false) := hr
  have hc := Triangle.close_control (Triangle.pair_control hg hg) (Link.state_mem hd (H.wire P))
  have he : ((matrices P).pair (matrices P)).Allows S
      ((Fintype.card X : ℂ)⁻¹ ^ 2 • Reader.controlled T.lineProjector T.lineProjector
        (fun s t => T.weight R (s+t))) := by
    simp only [Triangle.together,T.shifted_value,Fintype.sum_prod_type] at hc
    unfold Reader.controlled
    simp only [Finset.smul_sum,smul_smul]
    exact hc
  have hs (c : ℂ) (M : Op ((X × X) × (X × X))) :
      ((matrices P).pair (matrices P)).encode (c • M) =
        c • ((matrices P).pair (matrices P)).encode M := rfl
  have hu := OpenCone.smul he (((Fintype.card X : ℂ)⁻¹ ^ 2)⁻¹)
  rw [hs,inv_smul_smul₀ (pow_ne_zero 2 (inv_ne_zero (Splitting.card_ne (X := X))))] at hu
  exact hu

include H in
theorem density_test
    (h : ((matrices P).pair (matrices P)).Allows S
      (Register.control T.lineProjector T.lineProjector))
    {R : Op X} (hr : P.Allows S R) :
    T.DensityTest R := by
  classical
  exact T.lineReader.tested T.lineReader (fun _ => rfl) (fun _ => rfl)
    (fun s t => T.weight R (s+t)) (fun _ _ => Complex.normSq_nonneg _)
    (H.positive _ _ (H.shifted_gate T h hr))

include H in
theorem flat (h : Registered S P) {R : Op X} (hr : P.Allows S R)
    (hd : R.PosDef) (ht : trace R = 1) :
    R = (Fintype.card X : ℂ)⁻¹ • (1 : Op X) := by
  obtain ⟨n,agg,T',_,hg⟩ := h
  exact T'.flat hd ht (H.density_test T' hg hr)

end Physical

namespace Assembly

open Change

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {A : Bundle C} {S : Set (Gate A D)}
  {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
  {P : ∀ i, Placement C D (B i)} {f : Config B → ℂ} {j : I}

theorem Available.flat (hf : Available P S f) (H : Physical S) (h : Ready f)
    (hd : 1 < h.ranks.dim j) (hn : ∀ i, i ≠ j → h.ranks.rank {i,j} ≠ 1) :
    reduced f (Change.Bundle.one B j) = (Fintype.card (B j) : ℂ)⁻¹ • (1 : Op (B j)) :=
  H.flat (hf.unpaired H h hd hn) ((single P j).marginal hf) (h.full j)
    (reduced_trace f _ h.normalized)

end Assembly

end Holant.Pauli

