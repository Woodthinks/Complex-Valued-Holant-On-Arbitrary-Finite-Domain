import Holant.MachineFuseJoin
import Holant.MachineFuseSmall
import Holant.ClassicalMirror

/-!
# Removing and restoring a spectator in a copied line family
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Conditional
open scoped Kronecker ComplexOrder
variable {C D X Y I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {h k : History S} {P : Placement C D X}
  {Q : Placement C D Y} [Fintype I] {M : I → Op X} {R : Op Y}

theorem Copies.reorder {e : Y ≃ X} (he : Placement.Order Q P e)
    (hg : h.Copies P M) : h.Copies Q (fun i => (M i).submatrix e e) := by
  have hd := he.parallel (dual_order he)
  have t := Has.move hg (hd.parallel hd)
  have eq : (Register.control (outer ∘ M) (outer ∘ M)).submatrix
      ((e.prodCongr e).prodCongr (e.prodCongr e)) ((e.prodCongr e).prodCongr (e.prodCongr e)) =
      Register.control (fun i => outer ((M i).submatrix e e))
        (fun i => outer ((M i).submatrix e e)) := by
    ext
    simp only [Register.control,Matrix.submatrix_apply,Matrix.sum_apply]
    rfl
  rw [eq] at t
  exact t

theorem factor_spectator (M : I → Op X) (R : Op Y) :
    Register.control (fun i => outer (M i ⊗ₖ R)) (fun i => outer (M i ⊗ₖ R)) =
      ((Register.control (outer ∘ M) (outer ∘ M) ⊗ₖ (outer R ⊗ₖ outer R)).submatrix
        (weave (X × X) (Y × Y) (X × X) (Y × Y)) (weave _ _ _ _)).submatrix
          ((weave X Y X Y).prodCongr (weave X Y X Y)) ((weave _ _ _ _).prodCongr (weave _ _ _ _)) := by
  ext ⟨⟨⟨x,y⟩,⟨a,b⟩⟩,⟨⟨u,v⟩,⟨c,d⟩⟩⟩ ⟨⟨⟨x',y'⟩,⟨a',b'⟩⟩,⟨⟨u',v'⟩,⟨c',d'⟩⟩⟩
  change _ = Register.control (outer ∘ M) (outer ∘ M) ((x,a),(u,c)) ((x',a'),(u',c')) *
    (outer R (y,b) (y',b') * outer R (v,d) (v',d'))
  simp only [Register.control,Function.comp_apply,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    outer,Matrix.vecMulVec_apply,Pi.star_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (M i x a * R y b * star (M i x' a' * R y' b')) *
      (M i u c * R v d * star (M i u' c' * R v' d')) =
    (M i x a * star (M i x' a') * (M i u c * star (M i u' c'))) *
      (R y b * star (R y' b') * (R v d * star (R v' d')))
  rw [star_mul',star_mul']
  ring

theorem Copies.spectator_iff :
    h.Copies (P.pair Q) (fun i => M i ⊗ₖ R) ↔
      h.Has (((matrices P).pair (matrices P)).pair ((matrices Q).pair (matrices Q)))
        (Register.control (outer ∘ M) (outer ∘ M) ⊗ₖ (outer R ⊗ₖ outer R)) := by
  have hi : Placement.Order (matrices (P.pair Q)) ((matrices P).pair (matrices Q))
      (weave X Y X Y) := interleave P Q P.dual Q.dual
  have hj := interleave (matrices P) (matrices Q) (matrices P) (matrices Q)
  simp only [Copies,Function.comp_def,factor_spectator]
  constructor
  · intro ht
    have hu := (ht.move (hi.parallel hi).inverse).move hj.inverse
    simp only [Matrix.submatrix_submatrix] at hu
    exact hu
  intro ht
  exact (ht.move hj).move (hi.parallel hi)

variable [Fintype Y]

theorem Copies.shrink (hr : R ≠ 0)
    (hg : h.Copies (P.pair Q) (fun i => M i ⊗ₖ R)) :
    h.Copies P M := by
  have t := (Copies.spectator_iff.mp hg).left
  rw [left_tensor,Matrix.trace_kronecker] at t
  have hz : trace (outer R) ≠ 0 := by
    rw [outer,Matrix.trace_vecMulVec,dotProduct_comm,pack_trace]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr hr
  have u := t.smul (trace (outer R) * trace (outer R))⁻¹
  rw [inv_smul_smul₀ (mul_ne_zero hz hz)] at u
  exact u

variable [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq D] [Nonempty D]

theorem Copies.restore (H : Physical S) (hg : h.Copies P M) (hr : k.Has Q R) :
    (h.join k).Copies (P.pair Q) (fun i => M i ⊗ₖ R) := by
  have he := hr.line H
  apply Copies.spectator_iff.mpr
  exact Has.pair (hg.append H k) H ((he.pair H he).prepend H h)

end Holant.Pauli.History
