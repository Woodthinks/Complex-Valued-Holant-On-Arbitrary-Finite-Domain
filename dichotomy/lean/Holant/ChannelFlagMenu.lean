import Holant.ChannelFlagUnitModel
import Holant.DescentNormalize

/-!
# Feeding physical normal forms to the descent algorithm

This interface separates an instance-independent list of normalized
blocks from the scalars chosen for one particular occurrence.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Many.Restart


open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}


variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]



variable {X : Input v.A D I} {p : ℕ} {normal : Input k D I → Prop}

structure Menu (p : ℕ) (normal : Input k D I → Prop) (d : Data v pin X) where
  r : d.sites.Toral
  c : W → ℂ
  nonzero : ∀ w,c w ≠ 0
  scales : ∏ w,c w = d.form.scale
  u : Many.Group C D
  preserves : Physical.Respects (r.refined pin) u
  n : ℕ
  coprime : n.Coprime p
  cover : Regular.Covered pin (r.refined pin) (d.chartInput r c) n
  a : Input ℂ D I
  live : ∀ w t,a w t ≠ 0
  orders : ∀ w t,∃ q,v.Has p (a w t) q
  cost : Weight.lift (Descent.costs v p (r.P pin) a) ∈ Weight.Pattern.variations r.values
  h : Input v.A D I
  represents : Physical.Multiple pin (r.refined pin) a (Descent.complexify v h)
    (Local.act pin u (d.chartInput r c))
  retains : ∀ w t, Physical.Supported pin (r.refined pin) (Descent.complexify v h) w t →
    Physical.Supported pin (r.refined pin) (Descent.reduce v h) w t
  certificate : Regular.Certificate v pin (r.refined pin) (Descent.reduce v h)
  output : normal (fun w x => Descent.units v p a w (Physical.kind pin (r.refined pin) w x) * Descent.reduce v h w x)

theorem Menu.chart [CharP k p] (hp : p.Prime) {d : Data v pin X} (m : Menu p normal d) :
    Nonempty (Descent.Chart v p pin (Family v pin) normal X) := by
  obtain ⟨g,hm,hb,he⟩ := Descent.unit_model (P := m.r.P pin) hp m.live m.orders m.represents
    (d.chart_tuples m.r m.c m.u m.nonzero m.preserves) m.retains
  obtain ⟨ht,hs⟩ := m.certificate.tests m.n he hb
  have ho : normal (Descent.reduce v g) := by
    rw [show Descent.reduce v g = _ from funext fun w => funext fun x => he w x]
    exact m.output
  exact ⟨d.chart m.r m.c m.u m.scales m.preserves m.cost hm m.coprime m.cover ht hs ho⟩

end Holant.Many.Restart

namespace Holant.Oracle.Modular
open Channel.Filtration Descent Many.Restart
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
    {T : Integral.Model F} {G : Instance F} {k : Type} [Field k] [Finite k]
    {ρ : AdjoinRoot T.poly →+* k} {t : Physical.Input k D (ports G)}

theorem Reduced.from_menus (H : Many.Whole F) (h : Reduced T ρ G t)
    (hn : Physical.pack (Many.ends G) t ≠ 0)
    (hv : 0 < G.vertices) {p : ℕ} [CharP k p] (hp : p.Prime)
    (normal : ∀ L : Type, [Field L] → Physical.Input L D (ports G) → Prop)
    (hc : ∀ {L : Type} [Field L] [IsAlgClosed L] [CharP L p]
      (v : Place L) (X : Physical.Input v.A D (ports G)) (d : Data v (Many.ends G) X),
      Nonempty (Menu p (normal L) d)) :
    Normalizes normal t p := by
  have : Nonempty (Fin G.vertices) := ⟨⟨0,hv⟩⟩
  obtain ⟨L,l,m,c,j,v,b,_,_,hX,he,_⟩ := h.model hn p
  let X : Physical.Input v.A D (ports G) := fun u r => b (T.table (G.graph.label u) r)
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
  obtain ⟨a⟩ := hc v Y d
  exact a.chart hp

end Holant.Oracle.Modular
