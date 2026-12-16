import Holant.SpecializationSupport
import Holant.RankRect

/-!
# An algebraic witness for the uncompressed marginal

Every diagram evaluated on an algebraic balanced representative has
algebraic entries. The support compression can be chosen over the
algebraic numbers while retaining a failed projection test.
-/
set_option autoImplicit false
noncomputable section
namespace Holant
open Channel Filter Matrix

theorem Wiring.algebraic_eval {I D V E B : Type} {r : I → ℕ}
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    (g : Wiring r V E B) {f : (i : I) → (Fin (r i) → D) → ℂ}
    (h : ∀ i x, IsAlgebraic ℚ (f i x)) (x : B → D) :
    IsAlgebraic ℚ (g.eval f x) := by
  rw [← mem_algebraicClosure_iff]
  exact sum_mem fun _ _ => prod_mem fun _ _ => mem_algebraicClosure_iff.mpr (h _ _)

namespace Directed
variable {D : Type} [DecidableEq D] {T : Four D}

theorem algebraic_weight (h : ∀ i, IsAlgebraic ℚ (T i)) :
    ∀ i x, IsAlgebraic ℚ (weight T i x) := by
  intro i x
  cases i with
  | tensor b =>
    rw [weight]
    split
    · exact IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom (h _)
    exact h _
  | wire _ =>
    rw [weight]
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero

theorem algebraic_output [Fintype D] {a b c : ℕ} {K X Y : Type} (g : Test a b c)
    (u : K ≃ (Fin a → D)) (v : X ≃ (Fin b → D)) (w : Y ≃ (Fin c → D))
    (h : ∀ i, IsAlgebraic ℚ (T i)) :
    ∀ k x y, IsAlgebraic ℚ (output g T u v w k x y) :=
  fun _ _ _ => g.graph.algebraic_eval (algebraic_weight h) _

end Directed

namespace Specialization
variable {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y]
variable {t : Marginal.Tensor K X Y}

theorem family_tensor (h : ∀ i x y, IsAlgebraic ℚ (t i x y)) (a : ℂ) :
    ∀ᶠ k in along, family k (ofTensor (a • t)) = ofTensor ((sub k a) • t) := by
  have e : ∀ᶠ k in along, ∀ i, entry k (ofTensor (a • t) i) =
      ofTensor ((sub k a) • t) i := by
    apply eventually_all.mpr
    intro i
    exact entry_eq fun x y => (Tracks.own _).mul (Tracks.const (h i x y))
  exact e.mono fun _ g => funext g

theorem algebraic_defect (h : ∀ i x y, IsAlgebraic ℚ (t i x y)) (hf : ¬Marginal.Pass t) :
    ∃ d : Defect t, Rank.Entries d.A := by
  classical
  obtain ⟨d⟩ := defect_of_failure hf
  obtain ⟨k,hk,e,c,n⟩ := ((sub_ne d.nonzero).and ((family_tensor h d.scale).and
    ((family_compression d.compression).and (family_norm d.normalized)))).exists
  rw [e] at c
  have bad := fun hp => hf ((Marginal.pass_scale t _ hk).mp
    (matched_marginal_pass _ ((c.criterion (c.trace.symm.trans n)).mpr hp)))
  exact ⟨⟨sub k d.scale,hk,d.m,d.n,entry k d.A,entry k d.B,family k d.W,c,n,bad⟩,
    entry_alg k d.A⟩

end Specialization
end Holant
