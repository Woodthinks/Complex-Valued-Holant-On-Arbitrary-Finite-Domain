import Holant.ScalarPhaseAssemble
import Holant.ScalarBookCorrection
import Holant.ChannelFlagNormalModel

/-! The actual compatible covers test the phases of an empirical book.
After normalization the resulting table supplies the integral descent menu. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Finset Channel Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed PhaseFlow Pauli.Display
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M)

def UnitCover (t : ∀ u,Local.Directions (s.r.localDirections u)) {L : Set ℂ}
    (book : ∀ w,Book P.slots (s.r.updated s.adjusted t) L w) : Prop :=
  let f := s.r.updated s.adjusted t
  let net := P.viewed.branchNetwork f
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (edge : C → Equiv.Perm Ω) (x : Ω → ∀ w,Occupied s.Selection f w),
    (∀ q e,net.label e true (x (edge e q) (net.site e true)) =
      net.label e false (x q (net.site e false))) →
    let z := trace (Many.Local.tensor (Many.Local.liftPin pin edge)
      (fun u => (book u.2).phaseFree (x u.1 u.2)))
    z ≠ 0 → v.A.valuation z = 1

theorem book_factor {p : ℕ} [CharP k p] (hp : p.Prime) (hv : v.Rational p)
    (t : ∀ u,Local.Directions (s.r.localDirections u))
    (hnull : ∀ u,IsEmpty (I u) → s.r.updated s.adjusted t u = 1)
    {L : Set ℂ} (huL : v.Avoids L)
    (book : ∀ w,Book P.slots (s.r.updated s.adjusted t) L w) (hunit : P.UnitCover t book) :
    (P.viewed.branchNetwork (s.r.updated s.adjusted t)).Factor
      (fun e => s.Selection.block s.r (headAt pin e))
      (fun x => Character.order v hp ((book x.1).κ x.2)) := by
  rcases isEmpty_or_nonempty C with he|he
  · let _ := he
    refine ⟨0,0,0,fun _ => Submodule.zero_mem _,fun x => ?_⟩
    let heI : IsEmpty (I x.1) := ⟨fun i => isEmptyElim (pin ⟨x.1,i⟩).1⟩
    let _ := heI
    let f := s.r.updated s.adjusted t
    let y : Change.Config (s.Selection.Row x.1 x.2.val) := fun i => isEmptyElim i.1
    have hones := ket_nullary_one (N := d.sites) P.slots f x.1 heI (hnull x.1 heI) x.2.val
    have hprod : (book x.1).κ x.2 * (book x.1).g x.2 y = 1 :=
      ((book x.1).form x.2 y).symm.trans (congrFun hones y)
    have he' := congrArg v.A.valuation hprod
    rw [map_mul,huL _ ((book x.1).listed x.2 y) (right_ne_zero_of_mul (hprod.trans_ne one_ne_zero)),
      mul_one,map_one] at he'
    simpa [PhaseFlow.Network.pull] using
      (zero_order v hp hv ((book x.1).phase_ne_zero x.2)).mpr he'
  · let _ := he
    exact P.viewed.corrected_book_character_factor d.aligned (fun _ => rfl) d.valid
      s.w s.z t s.full s.corrects s.complete v hp hv book hunit

theorem book_normal_menu {p n : ℕ} [CharP k p] (hp : p.Prime) (hv : v.Rational p)
    (t : ∀ u,Local.Directions (s.r.localDirections u))
    (hnull : ∀ u,IsEmpty (I u) → s.r.updated s.adjusted t u = 1)
    (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n) (hn : 0 < n)
    {L extra : Set ℂ} (hL : L.Finite) (huL : v.Avoids L)
    (book : ∀ w,Book P.slots (s.r.updated s.adjusted t) L w) (hunit : P.UnitCover t book)
    (hAvoid : v.Avoids (localBookPalette (D := D) L b ((Fintype.card D + 1)^b) (Fintype.card D)))
    (hprime : MenuPrimeConditions D b
      (bookCoefficientPalette (D := D) hL b ((Fintype.card D + 1)^b) (Fintype.card D)) extra hn v p)
    [Nonempty W] :
    Nonempty (Menu p (fun y => Nonempty (NormalModel pin b M
      (bookCoefficientPalette (D := D) hL b ((Fintype.card D + 1)^b) (Fintype.card D)) extra y)) d) := by
  obtain ⟨a,t',ht',hphase⟩ := P.gauged_phase_palette hp hv t hnull hperiod hL huL book
    (P.book_factor hp hv t hnull huL book hunit) hAvoid
  obtain ⟨c,hc,hprod⟩ := d.scales
  exact P.integral_gauged_menu_with_model t' hp hv a c hc hprod hphase ht' hn hprime

end Holant.Many.Restart.EmpiricalScan.Placed
