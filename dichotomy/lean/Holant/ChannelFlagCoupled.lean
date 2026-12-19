import Holant.ChannelFlagUniformReduction
import Holant.ChannelFlagFactorMass

/-!
# Reduction of a complete factored coefficient table

The nonzero residue of the primal-dual pairing is the sole local
test. It supplies all needed normalizations, regardless of how the
complex tensor was originally factored.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Channel.Filtration.Rigid.Pieces
open Matrix Finset Link
open scoped Classical

variable {O L K J I : Type} [CommRing O] [Field L] [Field K]
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {X Y : J → Type} {Z : I → Type}
    [∀ j,Fintype (X j)] [∀ j,Fintype (Y j)] [∀ i,Fintype (Z i)]
    [∀ j,DecidableEq (X j)] [∀ j,DecidableEq (Y j)] [∀ i,DecidableEq (Z i)]
    [∀ j,Nonempty (X j)]
    (φ : O →+* L) (hφ : Function.Injective φ) (ρ : O →+* K)
    (hρ : ∀ z,ρ z ≠ 0 → IsUnit z)

structure Witness (φ : O →+* L) (ρ : O →+* K) (h l : Data O (Word Z) X Y)
    (f d : Word Z → L) (M N : Pairs L X Y) (f' d' : Word Z → K) (M' N' : Pairs K X Y) where
  g : Word Z → O
  u : Word Z → O
  P : Matrices O X Y
  Q : Matrices O X Y
  primary : h = product g P
  opposite : l = product u Q
  fg : ∃ a : L,a ≠ 0 ∧ φ ∘ g = a • f
  du : ∃ b : L,b ≠ 0 ∧ φ ∘ u = b • d
  pm : ∀ j,∃ c : L,(P j).map φ = c • (M j).val
  qn : ∀ j,∃ c : L,(Q j).map φ = c • (N j).val
  reads : ρ ∘ g = f'
  co_reads : ρ ∘ u = d'
  pf : ∀ j,(M' j).val = (P j).map ρ
  qg : ∀ j,(N' j).val = (Q j).map ρ
  mass : ρ (u ⬝ᵥ g) ≠ 0
  live : ∀ j,ρ (coupling (P j) (Q j)) ≠ 0
  inverse : ∀ j,∃ w : K,w ≠ 0 ∧ (N' j).valᵀ = w • (M' j).back

include hφ hρ in
theorem descend {h l : Data O (Word Z) X Y}
    {f d : Word Z → L} {M N : Pairs L X Y}
    (hf : Factor φ h f (fun j => (M j).val))
    (hd : Factor φ l d (fun j => (N j).val))
    (hu : Uniform f d)
    (ha : ∀ j, DualPair (M j) (N j))
    (hn : ρ (mass h l) ≠ 0) :
    ∃ (f' d' : Word Z → K) (M' N' : Pairs K X Y),
      Uniform f' d' ∧ Factor ρ h f' (fun j => (M' j).val) ∧
        Factor ρ l d' (fun j => (N' j).val) ∧
        (∀ j,Specializes φ ρ (M j) (M' j)) ∧
        Nonempty (Witness φ ρ h l f d M N f' d' M' N') := by
  obtain ⟨r,x,y,hr,ht⟩ := pivot hn
  obtain ⟨g,P,rfl,⟨a,ha',hg⟩,hP⟩ := hf.integral hφ hρ hr
  obtain ⟨u,Q,rfl,⟨b,hb',hu'⟩,hQ⟩ := hd.integral hφ hρ ht
  obtain ⟨h₀,h₁⟩ := all_live hn
  have hv : Uniform (φ ∘ g) (φ ∘ u) := by
    rw [hg,hu']
    exact hu.scale ha' hb'
  have hm (j : J) :
      ∃ F G : Map K (X j) (Y j), F.val = (P j).map ρ ∧ G.val = (Q j).map ρ ∧
        Specializes φ ρ (M j) F ∧ ∃ w : K,w ≠ 0 ∧ G.valᵀ = w • F.back := by
    obtain ⟨c,hc⟩ := hP j
    obtain ⟨e,he⟩ := hQ j
    exact pair_reduce φ hφ ρ hρ (ha j) hc he (h₁ j)
  choose F G hF hG hS hI using hm
  refine ⟨_,_,F,G,hv.reduce φ hφ ρ g u h₀,?_,?_,hS,
    ⟨⟨g,u,P,Q,rfl,rfl,⟨a,ha',hg⟩,⟨b,hb',hu'⟩,hP,hQ,rfl,rfl,hF,hG,h₀,h₁,hI⟩⟩⟩
  · intro t a b
    simp only [product_map,hF]
  intro t a b
  simp only [product_map,hG]

end Holant.Channel.Filtration.Rigid.Pieces
