import Holant.ResidueMatrixPieces
import Holant.MachineScanCoefficient
import Holant.MachineFrobenius
import Mathlib.RingTheory.LittleWedderburn

/-! A finite semisimple transport algebra splits as soon as its center
is split. The test uses the scalar Frobenius polynomial on central
elements, so it does not require a prescribed basis. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]

theorem semisimple_blocks_of_center [IsSemisimpleRing A]
    (h : ∀ z : A, (∀ a, Commute z a) → z ^ Fintype.card K = z) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) := by
  obtain ⟨n,F,d,_,_,_,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K A
  let _ (i : Fin n) : Finite (F i) := Module.finite_of_finite K
  let _ (i : Fin n) : Field (F i) := littleWedderburn (F i)
  have scalar_surj (i : Fin n) : Function.Surjective (algebraMap K (F i)) := by
    intro z
    apply (Extension.image_iff (algebraMap K (F i)) z).mpr
    let S : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (F j) := Pi.single i (Matrix.scalar _ z)
    have hS (u : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (F j)) : Commute S u := by
      show S * u = u * S
      funext j
      by_cases eq : j = i
      · subst j
        change S i * u i = u i * S i
        rw [show S i = Matrix.scalar _ z by simp [S]]
        exact Matrix.scalar_commute z (fun _ => mul_comm _ _) _
      · change S j * u j = u j * S j
        simp [S, Pi.single_eq_of_ne eq]
    have ht := h (e.symm S) (fun u => e.injective (by
      simp only [map_mul, e.apply_symm_apply]
      exact hS (e u)))
    have hpow := congrArg e ht
    simp only [map_pow, e.apply_symm_apply] at hpow
    let o : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
    have hi := congrFun hpow i
    change S i ^ Fintype.card K = S i at hi
    rw [show S i = Matrix.scalar _ z by simp [S], ← map_pow] at hi
    simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
      congrArg (fun M : Matrix (Fin (d i)) (Fin (d i)) (F i) => M o o) hi
  exact ⟨n,d,hd,⟨e.trans (.piCongrRight fun i => .mapMatrix <| .symm <| .ofBijective
    (Algebra.ofId K (F i)) ⟨(algebraMap K (F i)).injective,scalar_surj i⟩)⟩⟩

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  {F : Matrix (X × Y) Z K} {G : Matrix Z (X × Y) K} {T : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K}

omit [Fintype K] in
theorem Record.map {L : Type} [Field L] (θ : K →+* L) (h : Record F G T 1 Q) :
    Record (F.map θ) (G.map θ) (T.map θ) 1 (Q.map θ) := by
  have oneX : (1 : Matrix X X K).map θ = 1 := Matrix.map_one θ (map_zero θ) (map_one θ)
  have oneY : (1 : Matrix Y Y K).map θ = 1 := Matrix.map_one θ (map_zero θ) (map_one θ)
  refine ⟨?_,fun i j k l => congrArg θ (h.flip i j k l),?_,?_⟩
  · have u := congrArg (fun M : Matrix X X K => M.map θ) h.inverse
    rwa [Matrix.map_mul, firstTrace_map, Matrix.map_mul, oneX] at u
  · intro i j
    obtain ⟨_,M,hM⟩ := h.acts i j
    refine ⟨Matrix.mul_one _,M.map θ,?_⟩
    have u := congrArg (fun A : Matrix (X × Y) Z K => A.map θ) hM
    simpa only [Matrix.map_mul, pair_map, oneX, oneY,
      show (readPair Q (Matrix.single i j 1)).map θ = readPair (Q.map θ) (Matrix.single i j 1) by
        have r := read_map θ Q (Matrix.single i j 1)
        rwa [single_map] at r] using u
  · intro i j
    have u := congrArg (fun A : Matrix X X K => A.map θ) (h.fixed i j)
    change (read Q _).map θ = _ at u
    rwa [read_map, sample_map, Matrix.map_mul, single_map] at u

omit [Fintype K] in
theorem Record.center_map {L : Type} [Field L] (θ : K →+* L) (h : Record F G T 1 Q)
    (z : transportAlgebra F) (hz : ∀ a, Commute z a) :
    ∀ a : transportAlgebra (F.map θ), Commute (z.val.map θ) a.val := by
  intro a
  have h₁ := h.map θ
  rw [← h₁.identity a.property]
  induction a.val using Matrix.induction_on' with
  | h_zero =>
    rw [read_zero]
    exact Commute.zero_right _
  | h_add _ _ hu hv => rw [read_add]; exact hu.add_right hv
  | h_std_basis i j c =>
    rw [← show c • Matrix.single i j (1 : L) = Matrix.single i j c by simp, read_smul]
    apply Commute.smul_right
    have e := hz ⟨readPair Q (Matrix.single i j 1), h.into _⟩
    have he : Commute z.val (readPair Q (Matrix.single i j 1)) := congrArg Subtype.val e.eq
    have hh := he.map (θ.mapMatrix : Matrix X X K →+* Matrix X X L)
    change Commute (z.val.map θ) ((read Q (Matrix.single i j 1)).map θ) at hh
    rwa [read_map, single_map] at hh

theorem Record.trace_pieces_of_center (h : Record F G T 1 Q)
    (hc : ∀ z : transportAlgebra F, (∀ a, Commute z a) → z ^ Fintype.card K = z)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : K) ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (U : ∀ i, Fin (d i) → Fin (d i) → Matrix X X K) (m : Fin n → ℕ),
      (∀ i, NeZero (d i)) ∧ Pieces U m ∧ Space (Pieces.entries U) = (transportAlgebra F).toSubmodule ∧
      Pieces.normalized U m = Q := by
  let : IsSemisimpleRing (transportAlgebra F) := h.transport_semisimple
  obtain ⟨n,d,hd,⟨q⟩⟩ := semisimple_blocks_of_center hc
  let b (i : Fin n) : Fin (d i) := ⟨0,Nat.pos_of_ne_zero (hd i).out⟩
  obtain ⟨U,m,hU,hs⟩ := pieces_of_split q.symm b hchar
  refine ⟨n,d,U,m,hd,hU,hs,?_⟩
  have p := hU.projected
  rw [hs] at p
  exact Projection.unique p h.projected

end Holant.Oracle.Chart.Transfer
