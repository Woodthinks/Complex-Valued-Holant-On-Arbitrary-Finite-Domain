import Holant.MachineWeylBasis

/-!
# Algebraic transport of a matrix-line projection

The two matrices in a step are inverses, with the row coordinate at
the source and column coordinate at the target. Multiplying them by
reciprocal scalars leaves every propagated projection unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Relay
open Matrix Weyl
open scoped Kronecker

variable {R X Y : Type} [CommRing R] [Fintype X] [Fintype Y]

def turn (W : Matrix X Y R) (Z : Matrix Y X R) : Matrix (Y × Y) (X × X) R :=
  Matrix.of fun p q => W q.2 p.1 * Z p.2 q.1

def pass (W : Matrix X Y R) (Z : Matrix Y X R) (M : Matrix (X × X) (X × X) R) :=
  turn W Z * M * turn Wᵀ Zᵀ

omit [Fintype Y] in
theorem transfer (W : Matrix X Y R) (Z : Matrix Y X R) (M : Matrix X X R) :
    turn W Z *ᵥ flat M = flat ((Z * M * W)ᵀ) := by
  funext p
  simp only [turn,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.of_apply,
    flat,Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

omit [Fintype X] [Fintype Y] in
theorem scale (W : Matrix X Y R) (Z : Matrix Y X R) {c d : R} (h : c * d = 1) :
    turn (c • W) (d • Z) = turn W Z := by
  ext
  simp only [turn,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,h,one_mul]

omit [Fintype Y] in
theorem same (W : Matrix X Y R) (Z : Matrix Y X R) (M : Matrix (X × X) (X × X) R)
    {c d : R} (h : c * d = 1) : pass (c • W) (d • Z) M = pass W Z M := by
  rw [pass,Matrix.transpose_smul,Matrix.transpose_smul,scale W Z h,scale Wᵀ Zᵀ h]
  rfl

omit [Fintype Y] in
theorem mapped {S : Type} [CommRing S] (u : R →+* S)
    (W : Matrix X Y R) (Z : Matrix Y X R) (M : Matrix (X × X) (X × X) R) :
    (pass W Z M).map u = pass (W.map u) (Z.map u) (M.map u) := by
  ext
  simp only [pass,turn,Matrix.map_apply,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,
    map_sum,map_mul]

variable {k : Type} [Field k] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem changed (U V : Matrix X X k) (S T : Matrix Y Y k)
    (W : Matrix X Y k) (Z : Matrix Y X k) :
    turn (U * W * Sᵀ) (Tᵀ * Z * V) = Stack.action S T * turn W Z * Stack.action V U := by
  apply Matrix.mulVec_injective
  funext p
  let M : Matrix X X k := Matrix.of (fun i j => p (i,j))
  have he : p = flat M := rfl
  rw [he,transfer,← Matrix.mulVec_mulVec,← flat_move,← Matrix.mulVec_mulVec,
    transfer,← flat_move]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

omit [DecidableEq Y] in
theorem pass_changed {U V : Matrix X X k} {S T : Matrix Y Y k}
    (vu : V * U = 1) (W : Matrix X Y k) (Z : Matrix Y X k)
    (P : Matrix (X × X) (X × X) k) :
    pass (U * W * Sᵀ) (Tᵀ * Z * V) (Stack.action U V * P * Stack.action V U) =
      Stack.action S T * pass W Z P * Stack.action T S := by
  have f : (U * W * Sᵀ)ᵀ = S * Wᵀ * Uᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have g : (Tᵀ * Z * V)ᵀ = Vᵀ * Zᵀ * T := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [pass,f,g,changed,changed]
  simp only [pass,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Stack.action V U) (Stack.action U V),
    Stack.inv vu,Matrix.one_mul,← Matrix.mul_assoc (Stack.action V U) (Stack.action U V),
    Stack.inv vu,Matrix.one_mul]

end Holant.Oracle.Chart.Relay
