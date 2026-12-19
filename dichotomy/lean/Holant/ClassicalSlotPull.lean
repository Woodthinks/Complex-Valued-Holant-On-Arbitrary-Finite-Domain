import Holant.ClassicalGridTerminal

/-!
# Matched tests in rectangular coordinates

A normalized matched test on isometrically embedded wires restricts
to the initial coordinates. The proof compresses the Kraus matrices
directly and does not assume the ambient marginals have full support.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Conditional

variable {X Y A B C D K : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype K]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X A ℂ} {V : Matrix Y B ℂ} {W : K → Matrix A B ℂ}

theorem withdraw (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hm : Matched (choi (embed U V W))) : Matched (choi W) := by
  have ha : (Uᴴ)ᴴ * Uᴴ * sigma (embed U V W) = sigma (embed U V W) := by
    rw [Matrix.conjTranspose_conjTranspose,sigma_embed U V W hv,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ U,hu,Matrix.mul_one]
  have hb : (Vᴴ)ᴴ * Vᴴ * sigma (adj (embed U V W)) = sigma (adj (embed U V W)) := by
    rw [embed_adj,Matrix.conjTranspose_conjTranspose,sigma_embed V U _ hu,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one]
  have h := matched_embed hm Uᴴ Vᴴ ha hb
  have hW : embed Uᴴ Vᴴ (embed U V W) = W := by
    funext k
    rw [embed,embed,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hu,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]
  rwa [hW] at h

theorem pass_restrict {T : Op (A × B)} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (h : Reader.Pass (expand (U ⊗ₖ V) T)) : Reader.Pass T := by
  intro ht hn
  have hu' : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have he : expand (U ⊗ₖ V) T ≠ 0 := by
    intro hz
    apply hn
    rw [← expand_pull hu' T,hz,expand,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨c,hc,M,hM⟩ := h (expand_pos _ ht) he
  rw [← expand_scalar] at hM
  have hT : (c • T).PosSemidef := by
    rw [← expand_pull hu' (c • T),← hM]
    exact expand_pos _ M.rho_pos
  obtain ⟨W,hW⟩ := exists_choi hT
  let B' := Vᴴᵀ
  have hw : B'ᴴ * B' = 1 := by
    have h₁ : B'ᴴ = Vᵀ := by ext; simp [B']
    rw [h₁,show B' = Vᴴᵀ from rfl,← Matrix.transpose_mul,hv,Matrix.transpose_one]
  have h₁ : B'ᴴᵀ = V := by ext; simp [B']
  rw [← hW,← h₁,expand_choi] at hM
  exact ⟨c,hc,hW ▸ withdraw hu hw (W := W) ⟨M,hM⟩⟩

def padded (C D : Type) [DecidableEq C] [DecidableEq D] (T : Op (A × B)) :
    Op ((A × C) × (B × D)) :=
  (T ⊗ₖ ((1 : Op C) ⊗ₖ (1 : Op D))).submatrix
    (Mixing.weave A C B D) (Mixing.weave A C B D)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] in
theorem padded_apply (T : Op (A × B)) (a b : A) (x y : B) (c e : C) (d f : D) :
    padded C D T ((a,c),(x,d)) ((b,e),(y,f)) =
    T (a,x) (b,y) * ((1 : Op C) c e * (1 : Op D) d f) := rfl

omit [DecidableEq A] [DecidableEq B] in
theorem padded_positive {T : Op (A × B)} (ht : T.PosSemidef) :
    (padded C D T).PosSemidef :=
  (ht.kronecker (Matrix.PosSemidef.one.kronecker Matrix.PosSemidef.one)).submatrix _

omit [DecidableEq A] [DecidableEq B] in
theorem padded_trace (T : Op (A × B)) :
    trace (padded C D T) = trace T * (Fintype.card C * Fintype.card D : ℂ) := by
  let W := T ⊗ₖ ((1 : Op C) ⊗ₖ (1 : Op D))
  let l := Mixing.weave A C B D
  change ∑ p, W (l p) (l p) = _
  rw [l.sum_comp (fun p => W p p)]
  change trace (T ⊗ₖ ((1 : Op C) ⊗ₖ (1 : Op D))) = _
  rw [Matrix.trace_kronecker,Matrix.trace_kronecker,
    Matrix.trace_one,Matrix.trace_one]

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq B] in
theorem padded_left (T : Op (A × B)) :
    left (padded C D T) = (Fintype.card D : ℂ) • (left T ⊗ₖ (1 : Op C)) := by
  ext ⟨a,c⟩ ⟨b,e⟩
  simp only [left,Matrix.of_apply,Fintype.sum_prod_type,padded_apply,Matrix.one_apply_eq,
    mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]

theorem padded_pass [Nonempty C] [Nonempty D] {T : Op (A × B)}
    (ht : T.PosSemidef) (h : Reader.Pass (padded C D T)) : Reader.Pass T := by
  let E : Unit → Op C := fun _ => 1
  let F : Unit → Op D := fun _ => 1
  have he : Sectors E := ⟨fun _ => Matrix.conjTranspose_one,fun _ => Matrix.one_mul _,
    fun _ _ hn => (hn (Subsingleton.elim _ _)).elim,fun _ => one_ne_zero⟩
  have hf : Sectors F := ⟨fun _ => Matrix.conjTranspose_one,fun _ => Matrix.one_mul _,
    fun _ _ hn => (hn (Subsingleton.elim _ _)).elim,fun _ => one_ne_zero⟩
  let U := (1 : Op (A × C)).submatrix id (Equiv.prodComm C A)
  let V := (1 : Op (B × D)).submatrix id (Equiv.prodComm D B)
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _
      Function.bijective_id,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.submatrix_one_equiv]
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _
      Function.bijective_id,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.submatrix_one_equiv]
  have hz : expand (U ⊗ₖ V) (direct E F (fun _ => T)) = padded C D T := by
    let l := (Equiv.prodComm C A).prodCongr (Equiv.prodComm D B)
    have hc : U ⊗ₖ V = (1 : Op ((A × C) × (B × D))).submatrix id l := by
      rw [← Matrix.one_kronecker_one]
      rfl
    have hh : direct E F (fun _ => T) = (padded C D T).submatrix l l := by
      rw [direct,Fintype.sum_unique]
      ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨i,j⟩,⟨k,m⟩⟩
      exact mul_comm _ _
    rw [hc,hh,expand,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,Matrix.conjTranspose_one,Matrix.one_mul,
      Matrix.mul_one]
  rw [← hz] at h
  exact pass he hf (fun _ => ht) (pass_restrict hu hv h) ()

end Slot

end Holant.Pauli

