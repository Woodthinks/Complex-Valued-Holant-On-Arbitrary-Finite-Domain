import Holant.ScalarRouteLineTable
import Holant.ClassicalLiftGate

/-! A local squared line expectation is read by closing the rank-one line
registers against the vectorization of a ket density. Its support has an
integral zero-one witness. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Display

open Matrix Channel Channel.Register Cook.Directed Pauli.Conditional Pauli.Assembly Pauli.Change ClassicalSum
open scoped Classical Kronecker ComplexOrder MatrixOrder
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X] {G : Bundle C} {S : Set (Gate G D)}

theorem density_outer_available (H : Pauli.Physical S) {P : Placement C D X} {T : Op X}
    (h : P.Allows S T) (hermitian : Tᴴ = T) : (Pauli.Physical.matrices P).Allows S (Channel.outer T) := by
  have one : (Pauli.Physical.matrices P).Allows S (1 : Op (X × X)) :=
    Placement.allows_one H.identity H.ports
  have ht := ((h.pair h).mul one.turn).reverse
  have reshuffle : unshuffle (T ⊗ₖ T) = Channel.outer T := by
    simpa only [shuffle_outer,hermitian] using unshuffle_shuffle (Channel.outer T)
  rw [← undo_shuffle,reshuffle] at ht
  exact ht

omit [DecidableEq X] in
theorem trace_outer_mul_outer (U T : Op X) :
    trace (Channel.outer U * Channel.outer T) = trace (Uᴴ * T) * star (trace (Uᴴ * T)) := by
  rw [Channel.outer,Channel.outer,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (pack U),pack_trace,pack_trace]
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

omit [DecidableEq X] in
theorem trace_ket (U : Op X) (f : X → ℂ) :
    trace (Uᴴ * vecMulVec f (star f)) = star f ⬝ᵥ (Uᴴ *ᵥ f) := by
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec]
  exact dotProduct_comm _ _

variable {I σ F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {L : σ → Type} [∀ s,Fintype (L s)] {J : I → Type} [∀ i,Fintype (J i)]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] [∀ i,Nonempty (B i)]
  (Q : ∀ i,Placement C D (B i)) (f : Config B → ℂ)
  (M : ∀ i,J i → Op (B i)) (weights : ∀ i,J i → ℂ)

def lineLocal (j : ∀ i,J i) : ℂ :=
  star f ⬝ᵥ ((kron (fun i => (M i (j i))ᴴ)) *ᵥ f)

variable (H : Pauli.Physical S) (A : Catalog S L) {s : F → σ} (j : Tuple L s → ∀ i,J i)
  (h : Available Q S f)
  (line : ∀ i, Code S (Pauli.Physical.matrices (Q i)) (fun a => weights i a • Channel.outer (M i a)))
  (reads : Reads S (A.place s) (A.sectors s) (arena (fun i => Pauli.Physical.matrices (Q i)))
    (family (fun i a => weights i a • Channel.outer (M i a))) j)

omit [(i : I) → Fintype (J i)] [(i : I) → DecidableEq (B i)] [∀ (i : I), Nonempty (B i)] in
private theorem lineLocal_probe (a : ∀ i,J i) :
    trace (family (fun i k => weights i k • Channel.outer (M i k)) a *
      (Channel.outer (vecMulVec f (star f))).submatrix (zip B B).symm (zip B B).symm) =
      (∏ i,weights i (a i)) * (lineLocal f M a * star (lineLocal f M a)) := by
  let U := kron (fun i => M i (a i))
  have hk : family (fun i k => weights i k • Channel.outer (M i k)) a =
      (∏ i,weights i (a i)) • (Channel.outer U).submatrix (zip B B).symm (zip B B).symm := by
    ext x y
    simp only [family,kron,Matrix.of_apply,Matrix.submatrix_apply,Channel.outer,Matrix.vecMulVec_apply,
      Matrix.smul_apply,smul_eq_mul,Pi.star_apply,Finset.prod_mul_distrib]
    have pair (z : Config (fun i => B i × B i)) :
        pack U ((zip B B).symm z) = ∏ i, pack (M i (a i)) (z i) := rfl
    rw [pair,pair,star_prod]
  have trace_zip (Z : Op (Config B × Config B)) :
      trace (Z.submatrix (zip B B).symm (zip B B).symm) = trace Z :=
    (zip B B).symm.sum_comp fun i => Z i i
  rw [hk,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.submatrix_mul_equiv,
    trace_zip,trace_outer_mul_outer,trace_ket]
  have adj : Uᴴ = kron (fun i => (M i (a i))ᴴ) := by
    ext x y
    simp [U,kron,Matrix.conjTranspose_apply,star_prod]
  rw [adj]
  rfl

include H h line reads in
theorem lineLocal_weighted_square_has :
    (A.family H).has s (fun x => (∏ i,weights i (j x i)) * (lineLocal f M (j x) * star (lineLocal f M (j x)))) := by
  have hermitian : (vecMulVec f (star f))ᴴ = vecMulVec f (star f) :=
    (Matrix.posSemidef_vecMulVec_self_star f).isHermitian.eq
  have density := (arena_pair Q (fun i => (Q i).dual)).inverse.move (density_outer_available H (Available.whole h) hermitian)
  let code : Code S (arena (fun i => Pauli.Physical.matrices (Q i)))
      (family (fun i a => weights i a • Channel.outer (M i a))) :=
    ⟨family_sectors (fun i => (line i).sectors),copied_family H (fun i => (line i).copy)⟩
  have probe := A.signal H code reads (code.read_trace H density)
  simpa only [lineLocal_probe] using probe

include H h line reads in
theorem lineLocal_realizes {O K : Type} [CommRing O] [Field K] (φ : O →+* ℂ) (ρ : O →+* K)
    {test : Tuple L s → Prop}
    (agree : ∀ x, test x ↔ lineLocal f M (j x) ≠ 0) :
    ((A.family H).integral φ).Realizes ρ s {x | test x} := by
  refine A.support φ ρ H (lineLocal_weighted_square_has Q f M weights H A j h line reads) ?_
  intro x
  rw [agree,mul_ne_zero_iff,mul_ne_zero_iff,star_ne_zero]
  have first : (∏ i,weights i (j x i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hz => (line i).sectors.live (j x i) ?_
    simp [hz]
  exact ⟨fun h => ⟨first,h,h⟩,fun h => h.2.1⟩

end Holant.Pauli.Display
