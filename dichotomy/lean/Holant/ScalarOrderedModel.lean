import Holant.ScalarOrderedEmpiricalScan
import Holant.ChannelFlagUniformModel

/-! Keep the ordered scan in the normal model used by a numerical
evaluator. The phase adjustment and the paired chart are still chosen
after the scan has terminated. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Channel.Filtration Descent Pauli Cook.Directed
open Pauli.Sites Pauli.Sites.Scan
open Pauli.Sites.Selection (filteredAt)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ w,I w) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {x : Physical.Input k D I} (m : NormalModel pin b M L E x)

def Ordered (priority : Query I b (Fintype.card D) → ℕ)
    (earlier : ∀ a c j,priority (a,none) < priority (c,some j)) : Prop :=
  let s := m.scan
  let f := filteredAt s.r s.w
  let n := Sites.budget (Fintype.card D) b
  let W := m.restart.sites.observers f n (spectra D b) (ReplayOp.position D)
  let T := m.restart.orderedLayout s.arity priority earlier
  Chain m.restart.valid (Sites.Observes.gather m.restart.sites f n (spectra D b) (ReplayOp.position D))
    T s.initial s.terminal s.steps ∧
  s.terminal.Idle W (ReplayOp.position D) T f

end Holant.Many.Restart.EmpiricalScan.NormalModel

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Descent Pauli Many.Restart
open Pauli.Sites.Scan
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

theorem from_gauged_ordered {b r : ℕ} (hb : ∀ i : F.Label,F.degree i ≤ b)
    {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ} (hE : E.Finite)
    (priority : ∀ G : Instance F,Query (ports G) b (Fintype.card D) → ℕ)
    (earlier : ∀ G a c j,priority G (a,none) < priority G (c,some j))
    (phases : ∀ (G : Instance F), 0 < G.vertices → ∀ {p : ℕ}, p.Prime →
      ∀ {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (v : Place k), v.Rational p →
        (∀ {n : ℕ} (hn : 0 < n), n ≤ r → MenuPrimeConditions D b L E hn v p) →
        ∀ {X : Physical.Input v.A D (ports G)} {d : Data v (Many.ends G) X} (s : EmpiricalScan d b),
        (∀ t u, IsEmpty (ports G u) → s.r.updated s.adjusted t u = 1) →
        ∃ (P : EmpiricalScan.Placed s M) (a : EmpiricalScan.Placed.BlockAngles (s := s))
          (t : ∀ u, Local.Directions (s.r.localDirections u)) (n : ℕ) (_ : 0 < n),
          n ≤ r ∧ s.Selection.Period (s.r.updated s.adjusted t) n ∧
            ∀ w, Local.UnitPalette v L (s.r.labelsAt (Many.ends G) w) (P.gaugedTable (some a) t w)) :
    Nonempty (UniformNormalMenus F (fun G _k [_] y =>
      ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M L E y,m.Ordered (priority G) (earlier G))) := by
  refine ⟨⟨b,hb,L,r,E,hE,?_⟩⟩
  intro G hG p hp k _ _ _ v hv cond ha X d
  let _ : Nonempty (Fin G.vertices) := ⟨⟨0,hG⟩⟩
  obtain ⟨s,hchain,hidle,hs⟩ := d.empiricalScan_ordered ha (priority G) (earlier G)
  obtain ⟨P,a,t,n,hn,hr,ht,hL⟩ := phases G hG hp v hv cond s hs
  obtain ⟨c,hc,hprod⟩ := d.scales
  apply P.integral_menu_gauged a t c hc hprod hL hp hv ht hn (cond hn hr)
  let m : EmpiricalScan.NormalModel (Many.ends G) b M L E
      ((P.fittedWithGauge (some a) t c hc hprod hL).entry hp hv (cond hn hr).admissible).answer :=
    { p := p
      prime := hp
      place := v
      rational := hv
      input := X
      restart := d
      scan := s
      placement := P
      gauge := some a
      phase := t
      scalar := c
      nonzero := hc
      product := hprod
      palette := hL
      period := n
      positive := hn
      periodic := ht
      conditions := cond hn hr
      output := rfl }
  exact ⟨m,hchain,hidle⟩

end Holant.Oracle.Modular.UniformNormalMenus
