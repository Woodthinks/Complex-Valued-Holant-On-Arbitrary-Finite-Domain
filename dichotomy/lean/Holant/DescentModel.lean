import Holant.DescentGeometric
import Holant.DescentFibre
import Holant.DescentBundle
import Holant.PackedIntegral

/-! A single residue extension and a live target for the entire descent. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration Descent
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    {T : Integral.Model F} {G : Instance F} {k : Type} [Field k] [Finite k]
    {ρ : AdjoinRoot T.poly →+* k} {t : Physical.Input k D (ports G)}

theorem Reduced.model (h : Reduced T ρ G t) (hn : Physical.pack (Many.ends G) t ≠ 0)
    (p : ℕ) [CharP k p] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p)
      (j : k →+* L) (v : Place L) (b : AdjoinRoot T.poly →+* v.A),
      v.A.subtype.comp b = specialize T.α ∧ v.reduce.comp b = j.comp ρ ∧
      let X := bundle v (Many.ends G) (fun u r => b (T.table (G.graph.label u) r))
      Fibre v X (Packed.lift j (Physical.pack (Many.ends G) t)) ∧
      v.A.subtype ∘ X = Packed.ofOperator (scale T G • Many.network G) ∧
      ∀ R : Many.Representative G, Packed.Specializes (v.A.subtype ∘ X)
        (Packed.ofOperator (scale T G • R.val)) := by
  obtain ⟨L,l,m,c,j,v,b,hι,hφ⟩ := prolong (specialize T.α) (specialize_inj T) ρ p
  let X := b ∘ integral T G
  have ex : v.A.subtype ∘ X = Packed.ofOperator (scale T G • Many.network G) := by
    rw [← integral_complex]
    exact funext fun x => RingHom.congr_fun hι (integral T G x)
  have er : v.reduce ∘ X = Packed.lift j (packed T ρ G) := by
    rw [← integral_map T G ρ]
    exact funext fun x => RingHom.congr_fun hφ (integral T G x)
  refine ⟨L,l,m,c,j,v,b,hι,hφ,?_⟩
  have eb : bundle v (Many.ends G) (fun u r => b (T.table (G.graph.label u) r)) = X := by
    funext x
    simp only [bundle,X,Function.comp_apply,integral,map_prod]
  dsimp only
  rw [eb]
  refine ⟨⟨h.closed.residue j,?_,?_⟩,ex,fun R => ?_⟩
  · intro e
    exact hn (funext fun i => j.injective ((congrFun e i).trans (map_zero j).symm))
  · rw [er]
    exact Packed.below_lift _ h.below
  rw [ex]
  exact Packed.Specializes.of_limit (scaled_limit T G R)

end Holant.Oracle.Modular
