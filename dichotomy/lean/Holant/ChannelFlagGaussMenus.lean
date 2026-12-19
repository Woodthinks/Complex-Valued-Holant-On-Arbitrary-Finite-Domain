import Holant.ChannelFlagGaussAvoidance
import Holant.ChannelFlagMenu

/-!
# A single place for every change of coordinates in the induction

The choice here is made once, before passing to any representatives.
It permits the descent to use arbitrary complex bases and phases.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration Descent Many.Restart
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
    {T : Integral.Model F} {G : Instance F} {k : Type} [Field k] [Finite k]
    {ρ : AdjoinRoot T.poly →+* k} {t : Physical.Input k D (ports G)}

theorem Reduced.from_avoiding_menus (H : Many.Whole F) (h : Reduced T ρ G t)
    (hn : Physical.pack (Many.ends G) t ≠ 0)
    (hv : 0 < G.vertices) {p : ℕ} [CharP k p] (hp : p.Prime) {S : Set ℂ} (hs : S.Finite)
    (hl : (prolong_avoiding hs).choose < p)
    (normal : ∀ L : Type, [Field L] → Physical.Input L D (ports G) → Prop)
    (hc : ∀ {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
      (v : Place L), v.Rational p → v.Avoids S →
      ∀ (X : Physical.Input v.A D (ports G)) (d : Data v (Many.ends G) X),
      Nonempty (Menu p (normal L) d)) :
    Normalizes normal t p := by
  have : Nonempty (Fin G.vertices) := ⟨⟨0,hv⟩⟩
  let hi : Algebra.IsIntegral ℤ (AdjoinRoot (minpoly ℤ T.α)) :=
    AdjoinRoot.isIntegral_of_monic (minpoly.monic T.integral)
  obtain ⟨L,l,m,c,j,v,b,hι,hφ,hv,ha⟩ :=
    @Exists.choose_spec _ _ (prolong_avoiding hs) _ _ _ hi _ (specialize T.α) (specialize_inj T) ρ p _ hp hl
  let X : Physical.Input v.A D (ports G) := fun u r => b (T.table (G.graph.label u) r)
  have eb : bundle v (Many.ends G) X = b ∘ integral T G := by
    funext x
    simp only [bundle,X,Function.comp_apply,integral,map_prod]
  have he : v.A.subtype ∘ bundle v (Many.ends G) X =
      Packed.ofOperator (scale T G • Many.network G) := by
    rw [eb,← integral_complex]
    exact funext fun x => RingHom.congr_fun hι (integral T G x)
  have er : v.reduce ∘ bundle v (Many.ends G) X = Packed.lift j (packed T ρ G) := by
    rw [eb,← integral_map T G ρ]
    exact funext fun x => RingHom.congr_fun hφ (integral T G x)
  have hX : Fibre v (bundle v (Many.ends G) X) (Packed.lift j (Physical.pack (Many.ends G) t)) := by
    refine ⟨h.closed.residue j,?_,?_⟩
    · intro e
      exact hn (funext fun i => j.injective ((congrFun e i).trans (map_zero j).symm))
    rw [er]
    exact Packed.below_lift _ h.below
  have hx : Many.Local.tensor (Many.ends G) (complexify v X) = scale T G • Many.network G := by
    rw [bundle_generic,← Packed.ofOperator_tensor] at he
    ext x y
    exact congrFun he (Many.separate (x,y))
  obtain ⟨R⟩ := Many.representative_exists G
  have hf : Family v (Many.ends G) X := by
    refine ⟨scale T G • R.val,?_,_,H G R,(Has.generator R.val).scalar _⟩
    rw [hx]
    exact scaled_limit T G R
  refine ⟨L,l,m,c,j,descend (normal := normal L) hp ?_ X hf hX⟩
  intro Y hy f
  obtain ⟨d⟩ := hy.data f
  obtain ⟨a⟩ := hc v hv ha Y d
  exact a.chart hp

end Holant.Oracle.Modular
