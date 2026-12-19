import Holant.ManyProduct
import Holant.ManyTensor
import Holant.Whole

/-! Every nonzero balanced operator can be unpacked into local tensors
with algebraic entries, even if the limiting gauge is singular. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many

variable {W C D : Type} {I : W → Type} [Fintype W] [DecidableEq W]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

namespace Local
variable (pin : (Σ v, I v) ≃ C × Bool)

theorem cross_limit {T : Op C D} {g : ∀ v, (I v → D) → ℂ}
    (h : T ∈ closure (orbit (tensor pin g))) : Product.Cross (unpack pin T) := by
  apply closure_minimal _ (Product.closed.preimage (unpack_cont pin)) h
  rintro _ ⟨u,rfl⟩
  change Product.Cross (unpack pin (Many.act u (tensor pin g)))
  rw [← tensor_act,funext (unpack_tensor pin _)]
  exact Product.factors _

omit [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem unpack_ne {T : Op C D} (ht : T ≠ 0) : ∃ a, unpack pin T a ≠ 0 := by
  by_contra! hn
  apply ht
  ext x y
  simpa only [unpack,Equiv.symm_apply_apply,Matrix.zero_apply] using hn (layout pin (x,y))

structure ProductForm (T : Op C D) where
  scale : ℂ
  live : scale ≠ 0
  ket : ∀ v, (I v → D) → ℂ
  ket_ne : ∀ v, ket v ≠ 0
  scale_alg : IsAlgebraic ℚ scale
  ket_alg : ∀ v x, IsAlgebraic ℚ (ket v x)
  eq : ∀ a, unpack pin T a = scale * ∏ v, ket v (a v)

theorem product_limit {T : Op C D} {g : ∀ v, (I v → D) → ℂ}
    (h : T ∈ closure (orbit (tensor pin g))) (hn : T ≠ 0) (ha : Rank.Alg T) :
    Nonempty (ProductForm pin T) := by
  obtain ⟨a,he⟩ := unpack_ne pin hn
  have alg (x : Assignment I D) : IsAlgebraic ℚ (unpack pin T x) := ha _ _
  exact ⟨⟨unpack pin T a, he, Product.factor (unpack pin T) a,Product.factor_ne he,
    alg a,Product.factors_alg alg a,Product.decompose (cross_limit pin h) he⟩⟩

end Local

variable {F : Alphabet D} (G : Instance F)

abbrev Arity (v : Fin G.vertices) := Fin (F.degree (G.graph.label v))

def labels (v : Fin G.vertices) : (Arity G v → D) → ℂ := F.table (G.graph.label v)

theorem as_tensor : network G = Local.tensor (ends G) (labels G) := by
  ext x y
  exact network_entry G x y

variable {G}

theorem Representative.product (R : Representative G) (hn : R.val ≠ 0) :
    Nonempty (Local.ProductForm (ends G) R.val) := by
  have h := R.limit
  rw [as_tensor] at h
  exact Local.product_limit (ends G) h hn R.algebraic

end Holant.Many
