import Holant.ChannelCompression

/-!
# The matched criterion on arbitrary supports

A rectangular map is allowed whenever it is isometric on the occupied
frame. Applying it to the two ambient spaces transports the matched
decomposition. This works in both directions of the support restriction.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Frame

variable {I : Type} [Fintype I] [DecidableEq I] (F : Frame X I)

def IsometricOn (A : Matrix Y X ℂ) : Prop := ∀ i j, Aᴴ * A * F.unit i j = F.unit i j

theorem isometricOn_of_diagonal {A : Matrix Y X ℂ} {w : I → ℂ} (hw : ∀ i, w i ≠ 0)
    (he : Aᴴ * A * F.diagonal w = F.diagonal w) : F.IsometricOn A := by
  intro i j
  have hf := congrArg (fun Z : Op X => Z * F.unit i j) he
  change Aᴴ * A * F.diagonal w * F.unit i j = F.diagonal w * F.unit i j at hf
  rw [Matrix.mul_assoc,F.diagonal_mul,Matrix.mul_smul] at hf
  exact smul_right_injective (Op X) (hw i) hf

def transport (A : Matrix Y X ℂ) (h : F.IsometricOn A) : Frame Y I where
  vec i := A *ᵥ F.vec i
  orth i j := by
    have hh := congrArg Matrix.trace (h j i)
    rw [F.unit_trace,unit, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hh
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simpa only [eq_comm (a := i) (b := j)] using hh

end Frame

namespace Blocks

variable (M : Blocks X Y)

theorem leftWeight_ne (u : M.AB) : M.leftWeight u ≠ 0 := by
  unfold leftWeight
  exact mul_ne_zero (mul_ne_zero (M.p.mass_ne_zero _) ((M.eta _).mass_ne_zero _))
    ((M.beta _).mass_ne_zero _)

abbrev relocate (A : Matrix Z X ℂ) (B : Matrix L Y ℂ) (ha : M.L.IsometricOn A)
    (hb : M.R.bar.IsometricOn B) : Blocks Z L where
  n := M.n
  a := M.a
  b := M.b
  c := M.c
  p := M.p
  eta := M.eta
  beta := M.beta
  theta := M.theta
  L := M.L.transport A ha
  R := (M.R.bar.transport B hb).bar

theorem kraus_outer (u : M.BC) :
    M.kraus u = ∑ a : M.A u.1,
      (M.p.coeff u.1 * (M.beta u.1).coeff u.2.1 * (M.theta u.1).coeff u.2.2 *
        (M.eta u.1).coeff a) •
      vecMulVec (M.L.vec ⟨u.1,a,u.2.1⟩) (M.R.vec ⟨u.1,a,u.2.2⟩) := by
  ext x y
  simp only [kraus,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,mul_assoc]

theorem kraus_relocate (A : Matrix Z X ℂ) (B : Matrix L Y ℂ) (ha : M.L.IsometricOn A)
    (hb : M.R.bar.IsometricOn B) :
    (M.relocate A B ha hb).kraus = embed A B M.kraus := by
  funext u
  change (M.relocate A B ha hb).kraus u = A * M.kraus u * Bᴴ
  rw [kraus_outer,kraus_outer]
  simp only [relocate,Frame.transport,Frame.bar,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,star_star]

end Blocks

variable {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

theorem matched_embed [DecidableEq X] [DecidableEq Y] [DecidableEq L]
    (hm : Matched (choi V)) (A : Matrix Z X ℂ) (B : Matrix L Y ℂ)
    (ha : Aᴴ * A * sigma V = sigma V) (hb : Bᴴ * B * sigma (adj V) = sigma (adj V)) :
    Matched (choi (embed A B V)) := by
  obtain ⟨M,hM⟩ := hm
  change choi M.kraus = choi V at hM
  have he : sigma V = M.L.diagonal M.leftWeight :=
    (applyK_congr hM.symm 1).trans M.sigma_eq
  have hf : sigma (adj V) = M.reverse.L.diagonal M.reverse.leftWeight :=
    (applyK_congr (choi_adj_congr hM.symm) 1).trans
      ((M.applyK_reverse 1).symm.trans M.reverse.sigma_eq)
  rw [he] at ha
  rw [hf] at hb
  let hx := M.L.isometricOn_of_diagonal M.leftWeight_ne ha
  let hy := M.reverse.L.isometricOn_of_diagonal M.reverse.leftWeight_ne hb
  refine ⟨M.relocate A B hx hy,?_⟩
  rw [Blocks.rho,Blocks.kraus_relocate]
  exact embed_congr A B hM

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq L]
variable {A : Matrix X Z ℂ} {B : Matrix Y L ℂ}

theorem Compression.matched (c : Compression V W A B) : Matched (choi V) ↔ Matched (choi W) := by
  constructor
  · intro hm
    have ha : (Aᴴ)ᴴ * Aᴴ * sigma V = sigma V := by rw [Matrix.conjTranspose_conjTranspose,c.support]
    have hb : (Bᴴ)ᴴ * Bᴴ * sigma (adj V) = sigma (adj V) := by
      rw [Matrix.conjTranspose_conjTranspose,c.adjoint.support]
    have he := matched_embed hm Aᴴ Bᴴ ha hb
    rwa [c.compress] at he
  · intro hm
    have he := matched_embed hm A B (by rw [c.first,Matrix.one_mul]) (by rw [c.second,Matrix.one_mul])
    rwa [c.restore] at he

/-- Full KMS criterion for an arbitrary normalized state. -/
theorem Compression.criterion (c : Compression V W A B) (ht : Matrix.trace (choi V) = 1) :
    Matched (choi V) ↔ IsProjection W :=
  c.matched.trans (matched_iff_projection c.active (c.trace.trans ht))

theorem normalized_criterion (V : K → Matrix X Y ℂ) (ht : trace (choi V) = 1) :
    ∃ (m n : ℕ) (A : Matrix X (Fin m) ℂ) (B : Matrix Y (Fin n) ℂ)
      (W : K → Matrix (Fin m) (Fin n) ℂ),
      Compression V W A B ∧ (Matched (choi V) ↔ IsProjection W) := by
  obtain ⟨m,n,A,B,W,c⟩ := compression_exists V ht
  exact ⟨m,n,A,B,W,c,c.criterion ht⟩

theorem Density.criterion (R : Density X Y) :
    ∃ (m n : ℕ) (A : Matrix X (Fin m) ℂ) (B : Matrix Y (Fin n) ℂ)
      (W : X × Y → Matrix (Fin m) (Fin n) ℂ),
      Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ Supported W ∧ trace (choi W) = 1 ∧
        choi (embed A B W) = R.matrix ∧ (Matched R.matrix ↔ IsProjection W) := by
  obtain ⟨V,hv⟩ := exists_choi R.positive
  have ht : trace (choi V) = 1 := by rw [hv,R.normalized]
  obtain ⟨m,n,A,B,W,c,hc⟩ := normalized_criterion V ht
  exact ⟨m,n,A,B,W,c.first,c.second,c.active,c.trace.trans ht,by rw [c.restore,hv],hv ▸ hc⟩

end Holant.Channel