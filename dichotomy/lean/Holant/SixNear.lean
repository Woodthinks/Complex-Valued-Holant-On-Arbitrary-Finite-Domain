import Holant.SixPersistence
import Holant.SixFull
import Holant.SixRectangle

/-! Every passing overlap sufficiently close to the identity preserves
the classical label and separates the two remaining factors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}



open Filter Topology

theorem continuous_joined : Continuous (joined (a := a) (b := b)) := by
  have hc : Continuous (fun K : Op (Arms a b) => K ⊗ₖ K) := by
    apply continuous_matrix
    intro i j
    exact (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)
  exact (continuous_const.matrix_mul hc).matrix_mul continuous_const

theorem rectangular_near (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i)) :
    ∀ᶠ K in 𝓝 (1 : Op (Arms a b)), Passes (jointFlat (joined K)) → Rectangular K := by
  have h : ∀ᶠ K in 𝓝 (1 : Op (Arms a b)), ∀ i,
      K (arm i (e i) (f i)) (arm i (e i) (f i)) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_id.matrix_elem _ _).tendsto _).eventually_ne (by simp)
  suffices hr : ∀ᶠ K in 𝓝 (1 : Op (Arms a b)),
      Passes (jointFlat (joined K)) → (network (joined K)).rank ≤ n by
    filter_upwards [h,hr] with K hk hK hpass
    exact rectangle e f hk (hK hpass)
  by_cases hx : Nonempty (Arms a b)
  · by_contra hh
    let B := {K : Op (Arms a b) | ¬(Passes (jointFlat (joined K)) →
      (network (joined K)).rank ≤ n)}
    have hc : (1 : Op (Arms a b)) ∈ closure B :=
      mem_closure_iff_frequently.mpr (not_eventually.mp hh)
    let : FirstCountableTopology (Op (Arms a b)) :=
      inferInstanceAs (FirstCountableTopology (Arms a b → Arms a b → ℂ))
    obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hc
    have hm := local_rank (continuous_joined.continuousAt.tendsto.comp ht)
      (fun k => (not_imp.mp (hg k)).1) (first_gram f) (second_gram f)
    obtain ⟨k,hk⟩ := hm.exists
    exact hg k (fun _ => hk.le.trans (at_one_rank a b))
  have : IsEmpty (Arms a b) := not_nonempty_iff.mp hx
  exact Eventually.of_forall fun K _ =>
    (Matrix.rank_le_card_width _).trans (by simp)

end Holant.Six
