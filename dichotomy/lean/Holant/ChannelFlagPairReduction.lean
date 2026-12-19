import Holant.ChannelFlagReducedPaths

/-!
# Preserving the two endpoint inverses of a pure pair

The pairing of the matrix entries is the trace of a scalar matrix.
A surviving trace makes this scalar a unit in the integral local
ring. The normalized inverse therefore specializes together with
the forward matrix, uniformly over all lengths of a path.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Channel.Filtration.Link

open Matrix Finset
open scoped Classical
variable {O L K X Y : Type} [CommRing O] [Field L] [Field K]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (φ : O →+* L) (hφ : Function.Injective φ) (ρ : O →+* K)
    (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)

def DualPair (A B : Map L X Y) : Prop := ∃ l : L, B.valᵀ = l • A.back

def coupling (P Q : Matrix Y X O) : O := ∑ i, ∑ j, Q j i * P j i

omit [DecidableEq X] [DecidableEq Y] in
theorem coupling_trace (P Q : Matrix Y X O) :
    coupling P Q = Matrix.trace (Qᵀ * P) := by
  simp only [coupling,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem map_scale (a : O) (U : Matrix X Y O) :
    (a • U).map φ = φ a • U.map φ := by
  ext
  simp

include hφ in
omit [Fintype X] in
theorem pull_scalar (P : Matrix X X O) {z : L} (hz : P.map φ = z • 1) (a : O) (ha : φ a = z) :
    P = a • 1 := by
  have he : P.map φ = (a • (1 : Matrix X X O)).map φ := by
    rw [map_scale,Matrix.map_one _ (map_zero φ) (map_one φ),ha,hz]
  exact Matrix.ext fun i j => hφ (congrFun (congrFun he i) j)

include hφ hρ in
theorem pair_reduce [Nonempty X] {A B : Map L X Y} (hd : DualPair A B)
    {P Q : Matrix Y X O}
    {c d : L} (hp : P.map φ = c • A.val) (hq : Q.map φ = d • B.val)
    (hm : ρ (coupling P Q) ≠ 0) :
    ∃ F G : Map K X Y, F.val = P.map ρ ∧ G.val = Q.map ρ ∧ Specializes φ ρ A F ∧
      ∃ w : K,w ≠ 0 ∧ G.valᵀ = w • F.back := by
  obtain ⟨l,hl⟩ := hd
  have he : Qᵀ.map φ = (d*l) • A.back := by
    rw [Matrix.transpose_map,hq,Matrix.transpose_smul,hl,smul_smul]
  have hx : (Qᵀ * P).map φ = (d*l*c) • 1 := by
    rw [Matrix.map_mul,he,hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul,A.back_val]
  have hy : (P * Qᵀ).map φ = (d*l*c) • 1 := by
    rw [Matrix.map_mul,he,hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul,A.val_back,mul_comm c]
  let i := Classical.choice (inferInstance : Nonempty X)
  let a := (Qᵀ * P) i i
  have ha : φ a = d*l*c := by
    change (Qᵀ * P).map φ i i = _
    rw [hx,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  have ht := pull_scalar φ hφ _ hx a ha
  have hu := pull_scalar φ hφ _ hy a ha
  have hn : ρ a ≠ 0 := by
    rw [coupling_trace,ht,Matrix.trace_smul,smul_eq_mul,map_mul] at hm
    exact left_ne_zero_of_mul hm
  let r := (hρ a hn).unit.inv
  have hr : r * a = 1 := (hρ a hn).unit.inv_val
  have h₁ : (r • Qᵀ) * P = 1 := by
    rw [Matrix.smul_mul,ht,smul_smul,hr,one_smul]
  have h₂ : P * (r • Qᵀ) = 1 := by
    rw [Matrix.mul_smul,hu,smul_smul,hr,one_smul]
  have h₃ : (r • Pᵀ) * Q = 1 := by
    rw [Matrix.smul_mul,← Matrix.transpose_transpose Q,← Matrix.transpose_mul,ht,
      Matrix.transpose_smul,Matrix.transpose_one,smul_smul,hr,one_smul]
  have h₄ : Q * (r • Pᵀ) = 1 := by
    rw [Matrix.mul_smul,← Matrix.transpose_transpose Q,← Matrix.transpose_mul,hu,
      Matrix.transpose_smul,Matrix.transpose_one,smul_smul,hr,one_smul]
  let F : Map K X Y := ⟨P.map ρ,(r • Qᵀ).map ρ,
    by rw [← Matrix.map_mul,h₂,Matrix.map_one _ (map_zero ρ) (map_one ρ)],
    by rw [← Matrix.map_mul,h₁,Matrix.map_one _ (map_zero ρ) (map_one ρ)]⟩
  let G : Map K X Y := ⟨Q.map ρ,(r • Pᵀ).map ρ,
    by rw [← Matrix.map_mul,h₄,Matrix.map_one _ (map_zero ρ) (map_one ρ)],
    by rw [← Matrix.map_mul,h₃,Matrix.map_one _ (map_zero ρ) (map_one ρ)]⟩
  refine ⟨F,G,rfl,rfl,⟨⟨P,c,hp,rfl⟩,⟨r • Qᵀ,φ r * (d*l),
    by rw [map_scale,he,smul_smul],rfl⟩⟩,ρ a,hn,?_⟩
  change (Q.map ρ)ᵀ = ρ a • (r • Qᵀ).map ρ
  rw [map_scale,smul_smul,mul_comm,← map_mul,hr,map_one,one_smul,Matrix.transpose_map]

end Holant.Channel.Filtration.Link
