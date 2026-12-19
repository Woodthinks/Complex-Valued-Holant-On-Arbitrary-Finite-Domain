import Holant.ScalarLabels
import Holant.ScalarCatalog

/-! Additive factorization in the physical block spaces.  Division
by the common exponent takes place in a real subspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open ClassicalSum
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
attribute [local instance] tupleSort Family.tupleEq
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection) (r : N.Toral) [DecidableEq D]

def catalog : Display.Catalog S W.J where
  A := fun _ => D
  P := N.position
  E := fun p => (W.item p).E
  code := fun p => ⟨(W.item p).panel.sectors,(W.item p).panel.gate⟩

abbrev block (p : Σ v, I v) : Submodule ℝ (W.J p → ℝ) :=
  r.blockSpace (W.item p)

theorem full_character (H : Physical S) (L : Display.Character)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {s : T → Σ v, I v} {f : Tuple W.J s → ℂ} [Nonempty (Tuple W.J s)]
    (hf : (W.catalog.family H).has s f) (h : Scalar.Full f) :
    ∃ a : ∀ i, W.J (s i) → ℝ, (∀ i, a i ∈ W.block r (s i)) ∧
      ∀ x, f x ≠ 0 → L (f x) = ∑ i, a i (x i) := by
  obtain ⟨n,hn,_,g,hg,h0,he⟩ := W.catalog.product H hf h
  have hn' : (n:ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (n:ℝ)⁻¹ • fun j => L (g i j),fun i => ?_,fun x hx => ?_⟩
  · exact Submodule.smul_mem _ _ (r.block_character (W.item (s i)) H L (h0 i) (hg i))
  have hb := L.prod (fun i => h0 i (x i)) univ
  rw [← he x hx,L.pow hx] at hb
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,← hb,inv_mul_cancel_left₀ hn']

end Holant.Pauli.Sites.Selection
