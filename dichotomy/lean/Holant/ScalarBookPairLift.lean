import Holant.ScalarBookPurePalette
import Holant.MachineScanPlace

/-! The determinant-one choice of a physical pure Book pair gives
integral reductions of both the primal and its adjoint. They are true
rectangular inverses on the two spin spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Pauli Slot.Toral Oracle.Tour PhaseFlow.Palette
open Pauli.Sites.Selection.Plan.Viewed (protect)
open scoped Classical ComplexOrder

variable {X Y k : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Field k]
  {U : Matrix X Y ℂ} {E : Set ℂ} (π : Descent.Place k)

theorem det_one_pair_unitary (h : Proportional U) (dim : Fintype.card X = Fintype.card Y)
    (det : enumeratedDet U dim = 1) : U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
  obtain ⟨a,ha,left,right⟩ := h
  let e := (Fintype.equivFinOfCardEq (rfl : Fintype.card X = Fintype.card X)).symm
  let f := (Fintype.equivFinOfCardEq dim.symm).symm
  let A := U.submatrix e f
  have dA : A.det = 1 := det
  have hA : A * Aᴴ = a • 1 := by
    unfold A
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,left]
    exact congrArg (fun Q : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card X)) ℂ => a • Q)
      (Matrix.submatrix_one_equiv e)
  have hpow := congrArg Matrix.det hA
  rw [Matrix.det_mul,Matrix.det_conjTranspose,dA,star_one,one_mul,Matrix.det_smul,Matrix.det_one,
    mul_one,Fintype.card_fin] at hpow
  obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp ha.le
  have ar : (a.re : ℂ) = a := Complex.ext rfl hi
  have hre : a.re ^ Fintype.card X = 1 := by
    rw [← ar,← Complex.ofReal_pow] at hpow
    exact_mod_cast hpow.symm
  have one : a.re = 1 := (pow_left_inj₀ hn zero_le_one Fintype.card_pos.ne').mp (by simpa using hre)
  have eq : a = 1 := by simpa only [one,Complex.ofReal_one] using ar.symm
  simp only [eq, one_smul] at left right
  exact ⟨left,right⟩

omit [Nonempty X] in
theorem unitary_pair_lifts (hU : U * Uᴴ = 1 ∧ Uᴴ * U = 1)
    (entries : ∀ i j, U i j ∈ E) (avoid : π.Avoids (protect E)) :
    ∃ (M : Matrix X Y k) (N : Matrix Y X k), Along π U M ∧ Along π Uᴴ N ∧ M * N = 1 ∧ N * M = 1 := by
  have integral (z : ℂ) (hz : z ∈ protect E) : z ∈ π.A := by
    by_cases h : z = 0
    · simp [h]
    exact (π.A.valuation_le_one_iff _).mp (avoid z hz h).le
  let P : Matrix X Y π.A := fun i j => ⟨U i j, integral _ (Or.inl (entries i j))⟩
  let Q : Matrix Y X π.A := fun i j =>
    ⟨Uᴴ i j, integral _ (Or.inr (Set.mem_image_of_mem star (entries j i)))⟩
  have hP : P.map π.A.subtype = U := rfl
  have hQ : Q.map π.A.subtype = Uᴴ := rfl
  have prod {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
      (P : Matrix A B π.A) (Q : Matrix B A π.A)
      (h : P.map π.A.subtype * Q.map π.A.subtype = 1) : P.map π.reduce * Q.map π.reduce = 1 := by
    have eq : P * Q = 1 := by
      apply Matrix.ext
      intro i j
      apply Subtype.val_injective
      have e : (P * Q).map π.A.subtype = (1 : Matrix A A π.A).map π.A.subtype := by
        rw [Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]
      exact congrFun (congrFun e i) j
    rw [← Matrix.map_mul,eq,Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨P.map π.reduce,Q.map π.reduce,⟨P,hP,rfl⟩,⟨Q,hQ,rfl⟩,
    prod P Q (by rw [hP,hQ,hU.1]),prod Q P (by rw [hP,hQ,hU.2])⟩

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book

open Matrix Channel Cook.Directed Change Oracle.Tour Oracle.Chart.Transfer PhaseFlow.Palette
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V k : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V] [Field k]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {L : Set ℂ} {v : V}
  (b : Book F f L v) (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)
  (p : T.ready.LeftOut (W.retainedAt f v a.val))

omit [DecidableEq D] in
include b in
theorem normalized_pair_lifts (π : Descent.Place k)
    (avoid : π.Avoids (protect (detNormalized L (Fintype.card D)))) :
    ∃ (c : ℂ) (U : Matrix (PairLeft a T p) (PairRight a T p) ℂ)
      (P : Matrix (PairLeft a T p) (PairRight a T p) k)
      (Q : Matrix (PairRight a T p) (PairLeft a T p) k),
      c ≠ 0 ∧ U = c • pureRow a T p ∧ enumeratedDet U (pair_card a T p) = 1 ∧
      Oracle.Chart.Transfer.Along π U P ∧ Oracle.Chart.Transfer.Along π Uᴴ Q ∧ P * Q = 1 ∧ Q * P = 1 := by
  obtain ⟨c,U,hc,hU,hd,hmenu⟩ := b.normalized_pair a T p
  have hp : Slot.Toral.Proportional U := hU.symm ▸ (T.proportional p.val).scale hc
  have hu := det_one_pair_unitary hp (pair_card a T p) hd
  obtain ⟨P,Q,hP,hQ,hPQ,hQP⟩ := unitary_pair_lifts π hu hmenu avoid
  exact ⟨c,U,P,Q,hc,hU,hd,hP,hQ,hPQ,hQP⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
