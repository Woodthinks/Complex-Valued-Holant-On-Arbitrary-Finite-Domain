import Holant.ChannelFlagNormalModel
import Holant.MachineNormalMenus
import Holant.ScalarNullary

/-! A single placement format and bounded fitted phases supply the
uniform normal menus for a whole alphabet. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Descent Many.Restart Pauli
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

theorem from_empirical {b r : ℕ} (hb : ∀ i : F.Label, F.degree i ≤ b)
    {M : FiniteForm.Menu} (hM : FiniteForm.Enough M (Fintype.card D))
    {L : Finset ℂ} {E : Set ℂ} (hE : E.Finite)
    (phases : ∀ (G : Instance F), 0 < G.vertices → ∀ {p : ℕ}, p.Prime →
      ∀ {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (v : Place k), v.Rational p →
        (∀ {n : ℕ} (hn : 0 < n), n ≤ r → MenuPrimeConditions D b L E hn v p) →
        ∀ {X : Physical.Input v.A D (ports G)} {d : Data v (Many.ends G) X}
          {s : EmpiricalScan d b} (_P : EmpiricalScan.Placed s M),
        ∃ (P' : EmpiricalScan.Placed s M) (t : ∀ u, Local.Directions (s.r.localDirections u))
          (n : ℕ) (_ : 0 < n), n ≤ r ∧ s.Selection.Period (s.r.updated s.adjusted t) n ∧
            ∀ w, Local.UnitPalette v L (s.r.labelsAt (Many.ends G) w) (P'.table t w)) :
    Nonempty (UniformNormalMenus F (fun G _k [_] y =>
      Nonempty (EmpiricalScan.NormalModel (Many.ends G) b M L E y))) := by
  refine ⟨⟨b,hb,L,r,E,hE,?_⟩⟩
  intro G hG p hp k _ _ _ v hv cond ha X d
  let _ : Nonempty (Fin G.vertices) := ⟨⟨0,hG⟩⟩
  obtain ⟨s⟩ := d.empiricalScan ha
  obtain ⟨P⟩ := s.placed hM
  obtain ⟨P',t,n,hn,hr,ht,hL⟩ := phases G hG hp v hv cond P
  obtain ⟨c,hc,hprod⟩ := d.scales
  exact P'.integral_menu_with_model t hp hv c hc hprod hL ht hn (cond hn hr)

theorem from_gauged_empirical {b r : ℕ} (hb : ∀ i : F.Label, F.degree i ≤ b)
    {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ} (hE : E.Finite)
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
      Nonempty (EmpiricalScan.NormalModel (Many.ends G) b M L E y))) := by
  refine ⟨⟨b,hb,L,r,E,hE,?_⟩⟩
  intro G hG p hp k _ _ _ v hv cond ha X d
  let _ : Nonempty (Fin G.vertices) := ⟨⟨0,hG⟩⟩
  obtain ⟨s,hs⟩ := d.empiricalScan_nullary ha
  obtain ⟨P,a,t,n,hn,hr,ht,hL⟩ := phases G hG hp v hv cond s hs
  obtain ⟨c,hc,hprod⟩ := d.scales
  exact P.integral_gauged_menu_with_model t hp hv a c hc hprod hL ht hn (cond hn hr)

end Holant.Oracle.Modular.UniformNormalMenus
