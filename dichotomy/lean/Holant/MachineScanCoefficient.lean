import Holant.MachineScanProjection

/-! Coefficient-wise transport of the trace certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Field K]
  [DecidableEq X] [DecidableEq Y] {P D : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K} {F : Matrix (X × Y) Z K}



variable {O : Type} [CommRing O] (u : O →+* K)

def read {O : Type} [CommRing O] (V : Matrix (X × X) (X × X) O)
    (A : Matrix X X O) : Matrix X X O :=
  Matrix.of fun x y => ∑ i, ∑ j, V (x,i) (y,j) * A j i

def lastTrace {O : Type} [CommRing O] (R : Matrix (X × Y) (X × Y) O) :=
  firstTrace (R.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _))

def partner {O : Type} [CommRing O] (R : Matrix (X × Y) (X × Y) O)
    (T : Matrix Y Y O) (B : Matrix X X O) : Matrix Y Y O :=
  lastTrace ((B ⊗ₖ (1 : Matrix Y Y O)) * R) * T

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem pair_map {A B : Type} (M : Matrix X Y O) (N : Matrix A B O) :
    (M ⊗ₖ N).map u = M.map u ⊗ₖ N.map u := by
  ext ⟨x,i⟩ ⟨y,j⟩
  exact map_mul u _ _

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem firstTrace_map (R : Matrix (X × Y) (X × Y) O) :
    (firstTrace R).map u = firstTrace (R.map u) := by
  ext i j
  exact map_sum u _ _

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem lastTrace_map (R : Matrix (X × Y) (X × Y) O) :
    (lastTrace R).map u = lastTrace (R.map u) := by
  ext i j
  exact map_sum u _ _

omit [DecidableEq X] in
theorem partner_map (R : Matrix (X × Y) (X × Y) O)
    (T : Matrix Y Y O) (D : Matrix X X O) :
    (partner R T D).map u = partner (R.map u) (T.map u) (D.map u) := by
  rw [partner,partner,Matrix.map_mul,lastTrace_map,Matrix.map_mul,pair_map,
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [DecidableEq Y] in
theorem sample_map (R : Matrix (X × Y) (X × Y) O)
    (T : Matrix X X O) (D : Matrix Y Y O) :
    (sample R T D).map u = sample (R.map u) (T.map u) (D.map u) := by
  rw [sample,sample,Matrix.map_mul,firstTrace_map,Matrix.map_mul,pair_map,
    Matrix.map_one _ (map_zero _) (map_one _)]

omit [DecidableEq X] in
theorem read_map (V : Matrix (X × X) (X × X) O) (A : Matrix X X O) :
    (read V A).map u = readPair (V.map u) (A.map u) := by
  ext i j
  simp only [read,readPair,Matrix.of_apply,Matrix.map_apply,map_sum,map_mul]

omit [Fintype X] in
theorem single_map (i j : X) :
    (Matrix.single i j 1).map u = Matrix.single i j 1 := by
  ext x y
  simp [Matrix.single_apply]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem shifted {L : Type} [Field L] (φ : O →+* L) (hi : Function.Injective φ)
    {M N : Matrix X Y O} (e : M.map φ = N.map φ) : M.map u = N.map u := by
  ext i j
  exact congrArg u (hi (congrArg (fun R : Matrix X Y L => R i j) e))

end Holant.Oracle.Chart.Transfer
