import Holant.ChannelCompression

/-!
# Completion of an isometric frame

A projection gives an orthonormal basis after discarding zero eigenvalues,
including the zero-dimensional case. Complements of isometries on a common
domain have the same dimension. This extends a map between the two frames
to a unitary change of coordinates on the entire edge.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Channel.Corners Gauge
open scoped Classical MatrixOrder ComplexOrder

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

theorem projector_basis {P : M D} (hh : Pᴴ = P) (hp : P * P = P) :
    ∃ n, ∃ X : Matrix D (Fin n) ℂ, Xᴴ * X = 1 ∧ X * Xᴴ = P := by
  have h : P.PosSemidef := by
    have v := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hh,hp] at v
  let U := h.isHermitian.eigenvectorUnitary
  let w : D → ℂ := fun i => h.isHermitian.eigenvalues i
  let F := Channel.Frame.columns U
  have he : F.diagonal w = P :=
    (Channel.Frame.columns_diagonal U w).trans h.isHermitian.spectral_theorem.symm
  have hr : rotateDiagonal U w = P := h.isHermitian.spectral_theorem.symm
  have hi : w * w = w := rotateDiagonal_injective U
    (by rw [← rotateDiagonal_mul,hr,hp])
  let A := {i // w i ≠ 0}
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let f : Fin (Fintype.card A) ↪ D := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G := F.restrict f
  have h₁ : w ∘ f = 1 := by
    funext i
    exact mul_left_cancel₀ (e i).property ((congrFun hi (f i)).trans (mul_one _).symm)
  refine ⟨_,G.columnsMatrix,G.isometry,?_⟩
  rw [G.projector,← h₁,← he]
  change (∑ i, w (e i).val • F.unit (e i).val (e i).val) = ∑ i, w i • F.unit i i
  rw [Equiv.sum_comp e (fun a : A => w a.val • F.unit a.val a.val)]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i => w i ≠ 0)
    (fun i => w i • F.unit i i)
  have hz : (∑ i : {i // ¬w i ≠ 0}, w i.val • F.unit i.val i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [not_not.mp i.property,zero_smul]
  rwa [hz, add_zero] at hs

theorem complement_basis {A : Matrix D J ℂ} (ha : Aᴴ * A = 1) :
    ∃ n, ∃ X : Matrix D (Fin n) ℂ,
      Xᴴ * X = 1 ∧ X * Xᴴ = 1 - A * Aᴴ ∧ Xᴴ * A = 0 ∧
        (n : ℂ) = (Fintype.card D : ℂ) - (Fintype.card J : ℂ) := by
  have hh : (1 - A * Aᴴ)ᴴ = 1 - A * Aᴴ := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one]
  have hp : (1 - A * Aᴴ) * (1 - A * Aᴴ) = 1 - A * Aᴴ := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul,sub_self,sub_zero]
  obtain ⟨n,X,hx,he⟩ := projector_basis hh hp
  refine ⟨n,X,hx,he,?_,?_⟩
  · have hz : Xᴴ * (X * Xᴴ) * A = 0 := by
      rw [he,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,ha,
        Matrix.mul_one,sub_self,Matrix.mul_zero]
    rwa [← Matrix.mul_assoc,hx,Matrix.one_mul] at hz
  · have ht := congrArg Matrix.trace he
    rw [Matrix.trace_mul_comm,hx,Matrix.trace_sub,Matrix.trace_mul_comm A,ha,
      Matrix.trace_one,Matrix.trace_one,Matrix.trace_one,Fintype.card_fin] at ht
    exact ht

theorem extend_iso {A B : Matrix D J ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    ∃ U : Rot D, U.val * A = B := by
  obtain ⟨n,X,hx,he,h₀,hn⟩ := complement_basis ha
  obtain ⟨m,Y,hy,hf,h₁,hm⟩ := complement_basis hb
  have e : n = m := Nat.cast_injective (R := ℂ) (hn.trans hm.symm)
  subst m
  have h₂ : Aᴴ * X = 0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose h₀
  let U := B * Aᴴ + Y * Xᴴ
  have hu : U * A = B := by
    unfold U
    rw [Matrix.add_mul,Matrix.mul_assoc,ha,Matrix.mul_one,
      Matrix.mul_assoc,h₀,Matrix.mul_zero,add_zero]
  have hv : U * X = Y := by
    unfold U
    rw [Matrix.add_mul,Matrix.mul_assoc,h₂,Matrix.mul_zero,
      Matrix.mul_assoc,hx,Matrix.mul_one,zero_add]
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff.mpr ?_⟩,hu⟩
  have hs : Uᴴ = A * Bᴴ + X * Yᴴ := by
    simp only [U,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [Matrix.star_eq_conjTranspose,hs,Matrix.mul_add,← Matrix.mul_assoc,hu,← Matrix.mul_assoc U,hv,hf]
  abel

end Holant.Many.Restart