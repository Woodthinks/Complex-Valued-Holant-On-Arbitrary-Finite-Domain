import Holant.MachineFuseUniformAxis
import Holant.MachineFusePositions

/-!
# Rigidity of the free residual ket

The one-position density is flat. The two-position density factors
because a rank-one pair cannot contain a free position. Both moment
identities include slots of dimension one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Pauli.Change.Ready
open Matrix Channel Bundle Channel.Filtration Slot.Hilbert
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {f : Config T → ℂ} {h : Ready f} {s : Finset I}

theorem free_product {i j : I} (hne : i ≠ j) (hi : h.Free i)
    (flat : reduced f (one T i) = (Fintype.card (T i) : ℂ)⁻¹ • (1 : Op (T i))) :
    reduced f ((one T j).add i (by simp [hne])) =
      (reduced f (one T i)) ⊗ₖ (reduced f (one T j)) := by
  by_cases hd : 1 < h.ranks.dim i
  · exact h.product _ _ hd ((h.ranks.pair hd hne.symm).resolve_right
      (fun t => h.free_unpaired hi hd _ hne.symm t.2))
  have hl : Fintype.card (T i) ≤ 1 := le_of_not_gt hd
  let _ : Subsingleton (T i) := Fintype.card_le_one_iff_subsingleton.mp hl
  let _ : Unique (T i) := uniqueOfSubsingleton (Classical.arbitrary _)
  have hp := rest (f := f) (one T j) (j := i) (by simp [hne])
  rw [flat,← hp,Fintype.card_unique,Nat.cast_one,inv_one,one_smul]
  ext ⟨x,y⟩ ⟨a,b⟩
  rw [Matrix.kroneckerMap_apply,Matrix.one_apply,ite_eq_left (Subsingleton.elim x a),one_mul]
  rw [Channel.right,Matrix.of_apply,Fintype.sum_unique]
  rw [Subsingleton.elim x default,Subsingleton.elim a default]

variable (r : h.Retained s) (Q : h.Family) {z : Config T} (hz : f z ≠ 0)

include hz in
theorem Retained.read_moment (M : Op (Slice T s)) :
    (r.mass Q • star (r.registered Q z)) ⬝ᵥ (M *ᵥ r.registered Q z) =
      trace (reduced f (view T s) * M) := by
  rw [r.density Q hz,Matrix.smul_mul,Matrix.vecMulVec_mul,Matrix.trace_smul,
    Matrix.trace_vecMulVec,smul_dotProduct,dotProduct_comm (r.registered Q z),dotProduct_mulVec]

include hz in
theorem Retained.uniform (free : ∀ i : s, h.Free i)
    (flat : ∀ i : s, reduced f (one T i.val) =
      (Fintype.card (T i.val) : ℂ)⁻¹ • (1 : Op (T i.val))) :
    Rigid.Uniform (X := fun i : s => T i) (r.registered Q z)
      (r.mass Q • star (r.registered Q z)) := by
  have hv : (1 : Op (Config T))ᴴ * 1 = 1 := by simp
  refine ⟨by rw [r.norm Q hz]; exact one_ne_zero,?_,?_⟩
  · intro i
    refine ⟨_,inv_ne_zero (Splitting.card_ne (X := T i)),?_⟩
    intro M
    rw [r.read_moment Q hz,moment_one hv f,flat i,Matrix.smul_mul,Matrix.one_mul,
      Matrix.trace_smul,smul_eq_mul]
  intro i j hne
  refine ⟨(Fintype.card (T i) : ℂ)⁻¹ * (Fintype.card (T j) : ℂ)⁻¹,?_⟩
  intro M N
  rw [Matrix.mulVec_mulVec,r.read_moment Q hz,moment_two hv f hne,
    free_product (mt Subtype.ext hne) (free i) (flat i),← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker,flat i,flat j,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.one_mul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

end Holant.Pauli.Change.Ready

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Channel.Filtration Change Assembly Cook.Directed
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)] [∀ p, DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (H : Physical S) (v : V) (a : W.LabelsAt v)
  {f : ∀ v, Config (Local I B v) → ℂ} (avail : Available (N.P v) S (f v))
  {c : ℂ} {hr : Ready (c • W.ketAt f v a)}

include H avail in
theorem free_uniform (Q : hr.Family) {z : Config (W.Row v a)}
    (hz : (c • W.ketAt f v a) z ≠ 0) :
    Rigid.Uniform (X := fun i : hr.unpaired => W.Row v a i.val)
      (hr.survives.registered Q z)
      (hr.survives.mass Q • star (hr.survives.registered Q z)) := by
  classical
  have hi (i : hr.unpaired) : hr.Free i.val := (Finset.mem_filter.mp i.property).2
  apply hr.survives.uniform Q hz hi
  intro i
  exact History.on_position H ((Slot.Array.grid (W.grids v)).iso a) hr
    (W.ketAt_available H v a avail c) (W.all_free H v a avail hr i.val (hi i))

end Holant.Pauli.Sites.Selection
