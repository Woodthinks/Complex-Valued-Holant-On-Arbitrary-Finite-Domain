import Holant.ClassicalLocalRank

/-!
# Recognizing the central sectors of a matched state

A physical left projection that commutes with every slice and whose
projected marginal is a slice must be scalar on every matched block.
The spectator weights are retained throughout this argument.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open ClassicalSum.Slice

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (M : Blocks X Y)

omit [DecidableEq X] [DecidableEq Y] in
theorem slice_unit (i : Fin M.n) (a d : M.A i) (b : M.B i) :
    spectator M i a d * M.L.unit ⟨i,d,b⟩ ⟨i,d,b⟩ =
      (M.beta i).mass b • M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ := by
  rw [spectator,Matrix.sum_mul,Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Matrix.smul_mul,Frame.unit_mul,ite_eq_left rfl]
  intro c _ hc
  have hn : (⟨i,d,c⟩ : M.AB) ≠ ⟨i,d,b⟩ := by simpa using hc
  rw [Matrix.smul_mul,Frame.unit_mul,ite_eq_right hn,smul_zero]

theorem expanded (D : Op Y) :
    contraction M.rho D = ∑ i, ∑ a : M.A i, ∑ d : M.A i,
      M.read D i a d • scalar M i a d • spectator M i a d := by
  rw [Blocks.rho,contraction_choi,M.original_formula]
  simp only [gamma,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ => congrArg (M.read D i a d • ·) ?_
  rw [Blocks.shared,spectator,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show root (sigma M.kraus) * M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ * root (sigma M.kraus) =
    _ from M.gamma_unit ⟨i,a,b⟩ ⟨i,d,b⟩,smul_smul]
  apply congrArg (· • M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩)
  simp only [Blocks.amplitude,Slice.scalar,Amplitudes.mass]
  ring

theorem compression (D : Op Y) (i : Fin M.n) (a : M.A i) :
    spectator M i a a * contraction M.rho D * spectator M i a a =
      M.read D i a a • scalar M i a a •
        (spectator M i a a * spectator M i a a * spectator M i a a) := by
  rw [expanded,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.mul_sum,Matrix.sum_mul,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Matrix.mul_sum,Matrix.sum_mul,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · simp only [Matrix.mul_smul,Matrix.smul_mul]
      intro d _ hd
      have hn := annihilate M i i a d a a (by simpa using hd)
      rw [Matrix.mul_assoc,Matrix.smul_mul,Matrix.smul_mul,hn,smul_zero,smul_zero,Matrix.mul_zero]
    intro d _ hd
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hn := annihilate M i i a a d b (by simpa using hd.symm)
    rw [Matrix.mul_smul,Matrix.mul_smul,hn,smul_zero,smul_zero,Matrix.zero_mul]
  intro j _ hj
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hn := annihilate M i j a a d b (fun he => hj (Sigma.mk.inj he).1.symm)
  rw [Matrix.mul_smul,Matrix.mul_smul,hn,smul_zero,smul_zero,Matrix.zero_mul]

def Compatible (R : Op (X × Y)) (P : Op X) : Prop :=
  (∀ D : Op Y, P * contraction R D = contraction R D * P) ∧
    ∃ B : Op Y, P * Channel.left R = contraction R B

variable {M} {P : Op X}

omit [DecidableEq X] [DecidableEq Y] in
theorem commute (h : Compatible M.rho P) (i : Fin M.n) (a d : M.A i) :
    P * spectator M i a d = spectator M i a d * P := by
  have he := h.1 (M.reverse.shared i a d)
  rw [Blocks.rho,contraction_choi,extract,Matrix.mul_smul,Matrix.smul_mul] at he
  exact smul_right_injective _ (scalar_ne M i a d) he

theorem diagonal_scalar (h : Compatible M.rho P) (i : Fin M.n) (a : M.A i) :
    ∃ c : ℂ, ∀ b : M.B i,
      P * M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩ = c • M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩ := by
  obtain ⟨D,hD⟩ := h.2
  refine ⟨M.read D i a a,fun b => ?_⟩
  let u : M.AB := ⟨i,a,b⟩
  let L := M.L.unit u u
  let A := spectator M i a a
  let d := (M.beta i).mass b
  have ha : A * L = d • L := slice_unit M i a a b
  have hw : M.leftWeight u = scalar M i a a * d := by
    simp only [Blocks.leftWeight,Slice.scalar,Amplitudes.mass,u,d]
    ring
  have hb : Channel.left M.rho * L = (scalar M i a a * d) • L := by
    rw [M.left_rho,Frame.diagonal_mul,hw]
  have ht := compression M D i a
  change A * contraction M.rho D * A = M.read D i a a • scalar M i a a • (A * A * A) at ht
  have hh : A * P = P * A := (commute h i a a).symm
  rw [← hD,← Matrix.mul_assoc,hh] at ht
  have he := congrArg (· * L) ht
  simp only [Matrix.mul_assoc,Matrix.smul_mul] at he
  simp only [ha,Matrix.mul_smul,hb,smul_smul] at he
  have hn := (M.beta i).mass_ne_zero b
  have hz : d * (scalar M i a a * d) * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn (mul_ne_zero (scalar_ne M i a a) hn)) hn
  apply smul_right_injective _ hz
  refine he.trans ?_
  simp only [smul_smul]
  apply congrArg (· • L)
  ring

theorem scalar_block (h : Compatible M.rho P) (i : Fin M.n) :
    ∃ c : ℂ, P * MatchedSpace.block M i = c • MatchedSpace.block M i := by
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  obtain ⟨c,hc⟩ := diagonal_scalar h i a
  refine ⟨c,?_⟩
  rw [MatchedSpace.block_shared,Matrix.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Blocks.shared,Matrix.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := congrArg (· * M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩) (commute h i d a)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,slice_unit,hc b,Matrix.mul_smul,Matrix.mul_smul,
    slice_unit,smul_comm c] at he
  have hk := smul_right_injective _ ((M.beta i).mass_ne_zero b) he
  have hz := congrArg (· * M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩) hk
  rwa [Matrix.mul_assoc,Matrix.smul_mul,Frame.unit_mul,ite_eq_left rfl] at hz

theorem central (h : Compatible M.rho P) (hp : P * P = P) (i : Fin M.n) :
    P * MatchedSpace.block M i = 0 ∨ P * MatchedSpace.block M i = MatchedSpace.block M i := by
  obtain ⟨c,hc⟩ := scalar_block h i
  by_cases hz : c = 0
  · exact Or.inl (by rw [hc,hz,zero_smul])
  have he := congrArg (P * ·) hc
  rw [← Matrix.mul_assoc,hp,Matrix.mul_smul] at he
  have hh := he.symm.trans hc
  exact Or.inr (smul_right_injective _ hz hh)

end Center

end Holant.Pauli

