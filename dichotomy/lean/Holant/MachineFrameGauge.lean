import Holant.MachineFrameBlocks

/-!
# Gauge uniqueness of a simple matrix factor

For two charts of the same block, the coordinate change is a product
on the two outputs. Both inverse changes are exhibited. The proof
works in every characteristic and accommodates arbitrary rectangular
placements of the block in the ambient physical space.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Frame
open scoped Kronecker
variable {A B D T k : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Field k] [Nonempty A] [Nonempty B]

structure Product (S R : Matrix (A × B) (A × B) k) where
  X : Matrix A A k
  Z : Matrix A A k
  Y : Matrix B B k
  L : Matrix B B k
  xz : X * Z = 1
  zx : Z * X = 1
  yl : Y * L = 1
  ly : L * Y = 1
  forward : S = X ⊗ₖ Y
  reverse : R = Z ⊗ₖ L

variable {S R : Matrix (A × B) (A × B) k}

omit [Nonempty A] [Nonempty B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem assemble (X : Matrix A A k) (g : ∀ b c, ∃ z : k, block S b c = z • X) :
    ∃ Y : Matrix B B k, S = X ⊗ₖ Y := by
  choose y hy using g
  refine ⟨Matrix.of y, Matrix.ext ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  exact (congrArg (fun M : Matrix A A k => M i j) (hy b c)).trans (mul_comm _ _)

theorem factor (h : S * R = 1)
    (g : ∀ b c d e, ∃ z : k, block S b c * block R d e = z • (1 : Matrix A A k)) :
    Nonempty (Product S R) := by
  obtain ⟨b,c,hbc⟩ := block_pivot h
  obtain ⟨z,hz⟩ := g b c c b
  have nz : z ≠ 0 := by rintro rfl; rw [hz,zero_smul] at hbc; exact hbc rfl
  let X := block S b c
  let Z := z⁻¹ • block R c b
  have xz : X * Z = 1 := by
    rw [show Z = z⁻¹ • block R c b from rfl,Matrix.mul_smul]
    change z⁻¹ • (block S b c * block R c b) = _
    rw [hz,smul_smul,inv_mul_cancel₀ nz,one_smul]
  have zx : Z * X = 1 := mul_eq_one_comm.mp xz
  have p (i j : B) : ∃ t : k, block S i j = t • X := by
    obtain ⟨r,hr⟩ := g i j c b
    have w : block S i j * Z = (z⁻¹ * r) • (1 : Matrix A A k) := by
      rw [show Z = z⁻¹ • block R c b from rfl,Matrix.mul_smul,hr,smul_smul]
    refine ⟨z⁻¹ * r,?_⟩
    have u := congrArg (· * X) w
    rwa [Matrix.mul_assoc,zx,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at u
  have q (i j : B) : ∃ t : k, block R i j = t • Z := by
    obtain ⟨r,hr⟩ := g b c i j
    refine ⟨r,?_⟩
    change X * block R i j = _ at hr
    have u := congrArg (Z * ·) hr
    rwa [← Matrix.mul_assoc,zx,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at u
  obtain ⟨Y,hY⟩ := assemble X p
  obtain ⟨L,hL⟩ := assemble Z q
  have yl : Y * L = 1 := by
    obtain ⟨a⟩ := ‹Nonempty A›
    rw [hY,hL,← Matrix.mul_kronecker_mul,xz] at h
    exact Matrix.ext fun i j => by
      have w := congrArg (fun M : Matrix (A × B) (A × B) k => M (a,i) (a,j)) h
      simpa [Matrix.one_apply] using w
  exact ⟨⟨X,Z,Y,L,xz,zx,yl,mul_eq_one_comm.mp yl,hY,hL⟩⟩

variable [Fintype D] {P : Matrix D D k} {F : T → Matrix D D k}
  {U U' : Matrix D (A × B) k} {V V' : Matrix (A × B) D k}
  {W W' : T → Matrix A A k}

omit [Nonempty A] [Nonempty B] in
theorem swap (g : Frame P F U V W) (h : Frame P F U' V' W') :
    (V * U') * (V' * U) = 1 := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc V U' V',h.project,← g.project,
    ← Matrix.mul_assoc,g.inverse,Matrix.one_mul,g.inverse]

omit [Nonempty A] [Nonempty B] in
theorem commute (g : Frame P F U V W) (h : Frame P F U' V' W') (t : T) :
    (W t ⊗ₖ (1 : Matrix B B k)) * (V * U') =
      (V * U') * (W' t ⊗ₖ (1 : Matrix B B k)) := by
  rw [← g.slice,← h.slice,Matrix.mul_assoc (V * F t),← Matrix.mul_assoc U V U',
    g.project,← h.project,Matrix.mul_assoc U' V' U',h.inverse,Matrix.mul_one,
    ← Matrix.mul_assoc (V * U') (V' * F t),← Matrix.mul_assoc (V * U') V' (F t),
    Matrix.mul_assoc V U' V',h.project,← g.project,← Matrix.mul_assoc V U V,
    g.inverse,Matrix.one_mul]

theorem unique (g : Frame P F U V W) (h : Frame P F U' V' W') (f : Full W) :
    Nonempty (Product (V * U') (V' * U)) :=
  factor (g.swap h) (central f (g.commute h) (h.commute g))

end Holant.Oracle.Chart.Frame
