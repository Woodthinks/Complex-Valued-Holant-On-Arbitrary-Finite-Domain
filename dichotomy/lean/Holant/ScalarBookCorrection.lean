import Holant.ScalarBookBalance
import Holant.ScalarUnitCorrection

/-! An available controlled probe with unit normalized values produces
the incidence phase corrections on the physical branch network. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Gauge Change Assembly Cook.Directed
open Many.Local PhaseFlow Display Torus
open ClassicalSum
open Channel.Filtration.Local (Directions)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection}

section Probe
variable {E Z : Type} [Fintype E] [Nonempty E] [Fintype Z] {A : Z → Type}
  [∀ v, Fintype (A v)] {s : E → Σ v,I v}
  {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B]
  {P : Network (fun e => W.J (s e)) A}
  {m : Option (Cell A) → Cell A → ℕ}

theorem global_order_of_unit_probe (F : P.Cover m B Ω)
    (H : Physical S) (hπ : ∀ e, Function.Surjective (P.label e false))
    (hc : ∀ t x, 0 < m t x)
    (hr : ∀ x, Incidence.integral (m (some x)) - Incidence.integral (m none) =
      P.matrix.relation x)
    {k : Type} [Field k] (ν : Descent.Place k) {p : ℕ} [CharP k p]
    (hp : p.Prime) (hν : ν.Rational p)
    (κ : Cell A → ℂ) (hκ : ∀ a, κ a ≠ 0)
    {n : ℕ} (hn : 0 < n)
    {Y : Tuple W.J (fun z : Ω × E => s z.2) → ℂ}
    (hY : (W.catalog.family H).has (fun z : Ω × E => s z.2) Y)
    (u : Option (Cell A) → B → ℂ) (hu : ∀ t b, ν.A.valuation (u t b) = 1)
    (hform : ∀ t b, Y (F.labels t b) =
      (∏ q, ∏ z, κ ⟨z,F.word t b q z⟩)^n * u t b) :
    P.Factor (fun e => W.block r (s e)) (fun a => Character.order ν hp (κ a)) := by
  apply W.global_character r F H (Character.order ν hp) hπ hc hr hn hY
  intro t b
  let a (q : Ω) (z : Z) := κ ⟨z,F.word t b q z⟩
  have ha (q : Ω) : (∏ z, a q z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z _ => hκ _
  have hprod : (∏ q, ∏ z, a q z) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => ha q
  have hunit : u t b ≠ 0 := by
    intro h
    have hz := hu t b
    rw [h,map_zero] at hz
    exact zero_ne_one hz
  rw [hform]
  refine ⟨mul_ne_zero (pow_ne_zero n hprod) hunit,?_⟩
  rw [(Character.order ν hp).mul (pow_ne_zero n hprod) hunit,
    (zero_order ν hp hν hunit).mpr (hu t b),add_zero,(Character.order ν hp).pow hprod,
    (Character.order ν hp).prod ha]
  have hsum (q : Ω) : Character.order ν hp (∏ z, a q z) =
      ∑ z, Character.order ν hp (a q z) :=
    (Character.order ν hp).prod (fun z : Z => hκ ⟨z,F.word t b q z⟩) Finset.univ
  simp only [hsum,Network.Cover.cost,nsmul_eq_mul,a]

end Probe

namespace Plan.Viewed
variable {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) [Nonempty C]

theorem corrected_book_character_factor (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D) (H : Physical S)
    (w z t : ∀ v, Directions (r.localDirections v))
    (hw : W.FullAt (filteredAt r w)) (hz : ∀ v, r.Corrects (w v) (z v))
    (hc : W.CompleteAt (filteredAt r w))
    {k : Type} [Field k] (ν : Descent.Place k) {p : ℕ} [CharP k p]
    (hp : p.Prime) (hν : ν.Rational p)
    {L : Set ℂ}
    (book : ∀ v, Book F (r.updated (fun v => r.adjust (w v) (z v)) t) L v)
    (hunit :
      let f := r.updated (fun v => r.adjust (w v) (z v)) t
      let net := B.branchNetwork f
      ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
        (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v),
        (∀ q e, net.label e true (x (edge e q) (net.site e true)) =
          net.label e false (x q (net.site e false))) →
        let t₀ := trace (tensor (liftPin pin edge)
          (fun loc => (book loc.2).phaseFree (x loc.1 loc.2)))
        t₀ ≠ 0 → ν.A.valuation t₀ = 1) :
    let f := r.updated (fun v => r.adjust (w v) (z v)) t
    (B.branchNetwork f).Factor (fun e => W.block r (headAt pin e))
      (fun a => Character.order ν hp ((book a.1).κ a.2)) := by
  let q := fun v => r.adjust (w v) (z v)
  let f := r.updated q t
  have hf (v : V) : Available (N.P v) S (f v) := (r.phased_available (q v) (t v) H).source
  have hsup : ∀ q, SupportOf (marginal I (fun _ => D) f q) (N.active q) := by
    rintro ⟨v,i⟩
    change SupportOf (reduced (r.updated q t v) (Change.Bundle.one (fun _ : I v => D) i)) _
    rw [Toral.updated,r.rotatedInput_rho (q v) (t v) H]
    exact r.expanded_support (q v) i
  exact character_factor_of_unit_branch_contractions r
    (B.correctedBranchRealization h he H w z t hw hz hc) H (tied_sites h he) hf
    (fun e => B.branchNetwork_surjective hsup e false)
    (B.branchNetwork_balanced h he (branches_on A q t H))
    ν hp hν (fun v => (book v).κ) (fun v => (book v).phase_ne_zero)
    (fun v => (book v).project_eq_phase_smul) hunit

end Plan.Viewed
end Holant.Pauli.Sites.Selection
