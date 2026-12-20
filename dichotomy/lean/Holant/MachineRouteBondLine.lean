import Holant.MachineTerminalRetainedSlice
import Holant.MachineTerminalNativeProbe
import Holant.MachineRouteLineField

/-! A factorized physical pair stays one-line after the independent
joint changes of coordinates on all its input ports. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)

omit [∀ i,Fintype (D i)] in
theorem flatten_pair_nonzero {g : Config D → K} (live : g ≠ 0) :
    Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ()) ≠ 0 := by
  intro zero
  apply live
  funext x
  obtain ⟨⟨⟨a,b⟩,rest⟩,rfl⟩ := (pairWord (D := D) i j different).symm.surjective x
  have h := congrFun (congrFun zero (a,align.symm b)) rest
  simpa [flattenPair] using h

theorem oneLine_of_pair_cut (U : ∀ t,Matrix (D t) (D t) K)
    (f g : Config D → K) (M : Matrix (D i) (D j) K) (base : Config D)
    (pivot : M (base i) (base j) ≠ 0)
    (cut : ∀ x y,(∀ t,t ≠ i → t ≠ j → x t = y t) →
      f x * M (y i) (y j) = f y * M (x i) (x j))
    (shape : ∃ c : K,g = c • (kron U *ᵥ f)) (live : g ≠ 0) :
    OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ())) := by
  obtain ⟨s,hs⟩ := register_pair_factor i j different f M base pivot cut
  obtain ⟨c,rfl⟩ := shape
  let value (z : PairRest (D := D) i j) :=
    (kron (fun l : ({i,j}ᶜ : Finset I) => U l.val) *ᵥ s) z
  let matrix := U i * M * (U j)ᵀ
  have column (z : PairRest (D := D) i j) :
      readPairColumn i j different (c • (kron U *ᵥ f)) z = (c * value z) • matrix := by
    change c • readPairColumn i j different (kron U *ᵥ f) z = _
    rw [readPairColumn_kron i j different U f M s hs z,smul_smul]
  apply OneLine.of_outer (fun row => matrix row.1 (align row.2)) (fun z => c * value z)
    (flatten_pair_nonzero i j different align live)
  intro row z
  change readPairColumn i j different (c • (kron U *ᵥ f)) z row.1 (align row.2) = _
  rw [column]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_comm]

end Holant.Oracle.Chart.Weyl

namespace Holant.Oracle.Transfer
open Matrix Oracle.Chart.Weyl Pauli.Change ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j) (ι : K →+* L)

/-- The pure direction uses the actual joint tensor factorization. The
product direction uses the same numerical density and endpoint supports. -/
theorem bond_iff_joint_line {C : Type} [Fintype C]
    (P Q : Matrix (D i) (D i) K) (F : Matrix (D i × D i) C K)
    (g f : Config D → L) (U : ∀ t,Matrix (D t) (D t) L)
    (M : Matrix (D i) (D j) L) (base : Config D) (bond : Prop)
    (index : C ≃ PairRest (D := D) i j)
    (actual : F.map ι = (Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ())).submatrix id index)
    (support : Support Q)
    (trace : bond → P.trace ≠ 1)
    (pivot : bond → M (base i) (base j) ≠ 0)
    (cut : bond → ∀ x y,(∀ t,t ≠ i → t ≠ j → x t = y t) →
      f x * M (y i) (y j) = f y * M (x i) (x j))
    (shape : bond → ∃ c : L,g = c • (kron U *ᵥ f))
    (live : bond → g ≠ 0)
    (product : ¬bond → P.trace ≠ 1 → 1 < P.rank ∧
      ∃ (G : Matrix C (D i × D i) K) (c : K),c ≠ 0 ∧ F * G = c • (P ⊗ₖ Qᵀ)) :
    (P.trace ≠ 1 ∧ OneLine F) ↔ bond := by
  constructor
  · rintro ⟨nontrivial,line⟩
    by_contra noBond
    obtain ⟨rank,G,c,hc,hG⟩ := product noBond nontrivial
    exact product_not_line hc support rank hG line
  · intro h
    refine ⟨trace h,?_⟩
    apply (OneLine.map_iff ι F).mp
    rw [actual]
    have line := oneLine_of_pair_cut i j different align U f g M base (pivot h) (cut h) (shape h) (live h)
    refine ⟨?_,?_⟩
    · intro zero
      apply line.1
      ext a z
      have e := congrFun (congrFun zero a) (index.symm z)
      simpa only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply,Matrix.zero_apply] using e
    · intro a b c d
      exact line.2 a b (index c) (index d)

end Holant.Oracle.Transfer
