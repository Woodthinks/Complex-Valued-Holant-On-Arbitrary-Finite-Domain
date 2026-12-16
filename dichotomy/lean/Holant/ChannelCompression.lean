import Holant.MatchedReverse

/-!
# Restriction to the marginal supports

A rectangular pair of isometries embeds a Kraus family without changing
its nonzero content. The two Gram supports yield a smaller family with
faithful marginals. The support dimensions may be different.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


variable {J : Type} [Fintype J]

def embed (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (W : K → Matrix Z L ℂ) :
    K → Matrix X Y ℂ := fun k => A * W k * Bᴴ

omit [Fintype X] [Fintype Y] [Fintype K] in
theorem embed_adj (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (W : K → Matrix Z L ℂ) :
    adj (embed A B W) = embed B A (adj W) := by
  funext k
  rw [adj, embed, embed, adj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype X] in
theorem embed_applyK (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (W : K → Matrix Z L ℂ)
    (C : Op Y) :
    applyK (embed A B W) C = A * applyK W (Bᴴ * C * B) * Aᴴ := by
  simp only [applyK,embed,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [Fintype X] in
theorem embed_congr [DecidableEq Y] (A : Matrix X Z ℂ) (B : Matrix Y L ℂ)
    {W : K → Matrix Z L ℂ} {W' : J → Matrix Z L ℂ} (he : choi W = choi W') :
    choi (embed A B W) = choi (embed A B W') := by
  apply choi_ext
  intro C
  rw [embed_applyK,embed_applyK,applyK_congr he]

omit [Fintype X] in
theorem sigma_embed [DecidableEq Y] [DecidableEq L] (A : Matrix X Z ℂ) (B : Matrix Y L ℂ)
    (W : K → Matrix Z L ℂ) (hb : Bᴴ * B = 1) :
    sigma (embed A B W) = A * sigma W * Aᴴ := by
  rw [sigma,embed_applyK,Matrix.mul_one,hb]
  rfl

theorem projection_kraus [DecidableEq X] [DecidableEq Y] (V : K → Matrix X Y ℂ)
    (P : Op X) (hp : P * sigma V = sigma V) (k : K) : P * V k = V k := by
  have he : (P - 1) * sigma V = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
  have hs : ∑ i, ((P - 1) * V i) * ((P - 1) * V i)ᴴ = 0 := by
    have hv := congrArg (· * (P - 1)ᴴ) he
    simpa only [sigma,applyK,Matrix.mul_one,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,Matrix.zero_mul] using hv
  have hz := (gram_sum_zero_iff (fun i => (P - 1) * V i)).mp hs k
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz

namespace Frame
variable {I : Type} [Fintype I] [DecidableEq I] (F : Frame X I)

def columnsMatrix : Matrix X I ℂ := Matrix.of fun x i => F.vec i x

omit [Fintype I] in
theorem isometry : F.columnsMatrixᴴ * F.columnsMatrix = 1 := by
  ext i j
  exact F.orth i j

theorem matrix_diagonal (w : I → ℂ) :
    F.columnsMatrix * Matrix.diagonal w * F.columnsMatrixᴴ = F.diagonal w := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,columnsMatrix,Matrix.of_apply,
    Frame.diagonal,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem projector : F.columnsMatrix * F.columnsMatrixᴴ = F.diagonal 1 := by
  rw [← F.matrix_diagonal, Matrix.diagonal_one',Matrix.mul_one]

theorem projection_fixes (w : I → ℂ) :
    (F.columnsMatrix * F.columnsMatrixᴴ) * F.diagonal w = F.diagonal w := by
  rw [F.projector,F.diagonal_product]
  simp only [Pi.one_apply,one_mul]

theorem compression (w : I → ℂ) :
    F.columnsMatrixᴴ * F.diagonal w * F.columnsMatrix = Matrix.diagonal w := by
  rw [← F.matrix_diagonal,← Matrix.mul_assoc,← Matrix.mul_assoc,F.isometry,Matrix.one_mul,
    Matrix.mul_assoc,F.isometry,Matrix.mul_one]

end Frame

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq L]

/-- A presentation of the same state on its two supports. -/
structure Compression (V : K → Matrix X Y ℂ) (W : K → Matrix Z L ℂ)
    (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) : Prop where
  first : Aᴴ * A = 1
  second : Bᴴ * B = 1
  active : Supported W
  restore : embed A B W = V

variable {A : Matrix X Z ℂ} {B : Matrix Y L ℂ} {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

omit [DecidableEq X] [DecidableEq Y] in
theorem Compression.compress (c : Compression V W A B) : embed Aᴴ Bᴴ V = W := by
  rw [← c.restore]
  funext k
  simp only [embed,Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,c.first,Matrix.one_mul,Matrix.mul_assoc,
    c.second,Matrix.mul_one]

omit [DecidableEq X] [DecidableEq Y] in
theorem Compression.adjoint (c : Compression V W A B) : Compression (adj V) (adj W) B A :=
  ⟨c.second,c.first,c.active.adjoint,by rw [← embed_adj,c.restore]⟩

omit [DecidableEq X] in
theorem Compression.left_state (c : Compression V W A B) : A * sigma W * Aᴴ = sigma V := by
  rw [← sigma_embed A B W c.second,c.restore]

omit [DecidableEq X] in
theorem Compression.trace (c : Compression V W A B) : Matrix.trace (choi W) = Matrix.trace (choi V) := by
  rw [← left_trace, ← left_trace (choi V), left_choi,left_choi]
  change Matrix.trace (sigma W) = Matrix.trace (sigma V)
  rw [← c.left_state,Matrix.trace_mul_comm,← Matrix.mul_assoc,c.first,Matrix.one_mul]

omit [DecidableEq X] in
theorem Compression.support (c : Compression V W A B) : A * Aᴴ * sigma V = sigma V := by
  rw [← c.left_state,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A Aᴴ A,c.first,
    Matrix.mul_one]

omit [Fintype Z] [DecidableEq Z] in
theorem compress_sigma (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (V : K → Matrix X Y ℂ)
    (hb : B * Bᴴ * sigma (adj V) = sigma (adj V)) :
    sigma (embed Aᴴ Bᴴ V) = Aᴴ * sigma V * A := by
  rw [sigma, embed_applyK, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_one]
  have he : applyK V (B * Bᴴ) = sigma V := by
    simp only [applyK,sigma,Matrix.mul_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc]
    exact congrArg (V k * ·) (projection_kraus (adj V) _ hb k)
  rw [he]

omit [DecidableEq X] in
theorem frame_positive {I : Type} [Fintype I] [DecidableEq I] (F : Frame X I)
    (p : Amplitudes I) : (F.columnsMatrixᴴ * F.diagonal p.mass * F.columnsMatrix).PosDef := by
  rw [F.compression,Matrix.posDef_diagonal_iff]
  intro i
  have hi : 0 < p.coeff i := Complex.pos_iff.mpr ⟨p.positive i,rfl⟩
  exact pow_pos hi _

theorem compression_exists (V : K → Matrix X Y ℂ) (ht : trace (choi V) = 1) :
    ∃ (m n : ℕ) (A : Matrix X (Fin m) ℂ) (B : Matrix Y (Fin n) ℂ)
      (W : K → Matrix (Fin m) (Fin n) ℂ), Compression V W A B := by
  have hx : trace (sigma V) = 1 := by rw [sigma,← left_choi,left_trace,ht]
  have hy := (sigma_adjoint_trace V).trans ht
  have px : (sigma V).PosSemidef := applyK_pos V Matrix.PosSemidef.one
  have py : (sigma (adj V)).PosSemidef := applyK_pos _ Matrix.PosSemidef.one
  obtain ⟨m,F,p,hp⟩ := Frame.spectral_frame px hx
  obtain ⟨n,G,q,hq⟩ := Frame.spectral_frame py hy
  let A := F.columnsMatrix
  let B := G.columnsMatrix
  have ha : A * Aᴴ * sigma V = sigma V := by rw [← hp]; exact F.projection_fixes _
  have hb : B * Bᴴ * sigma (adj V) = sigma (adj V) := by rw [← hq]; exact G.projection_fixes _
  refine ⟨m,n,A,B,embed Aᴴ Bᴴ V,F.isometry,G.isometry,⟨?_,?_⟩,?_⟩
  · have he : A * Aᴴ * sigma (adj (adj V)) = sigma (adj (adj V)) := by rw [adj_adj]; exact ha
    rw [embed_adj,compress_sigma B A (adj V) he,← hq]
    exact frame_positive G q
  · rw [compress_sigma A B V hb,← hp]
    exact frame_positive F p
  · funext k
    simp only [embed,Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,projection_kraus V _ ha k,Matrix.mul_assoc]
    have he := congrArg Matrix.conjTranspose (projection_kraus (adj V) _ hb k)
    simpa only [adj,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using he

end Holant.Channel