import Holant.ClassicalRoutePhaseRepeat
import Holant.ClassicalRoutePullbackHistory
import Holant.ClassicalRoutePhaseVisits
import Holant.ClassicalRouteCancellation
import Holant.ClassicalRoutePhaseAggregate

/-! Evaluate the corrected transfer power from the actual pulled
phases and the marked visits of its repeated pure history. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral Pauli.Route
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}
  {g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x : W.Point} {M T : Op (SpaceAt x)} {n : ℕ}
  {P Q : ∀ x : W.Point, Op (SpaceAt x)}

theorem PhaseHistory.cancel_cut (H : Pauli.Physical S) (w u : ∀ v, Directions (r.localDirections v))
    (ha : W.Dual r A) (hf : W.Flat (r.updated w u))
    (hP : ∀ x, ∃ p ∈ weightSpace A x, P x = angleGate (coordinates A x) p)
    (hQ : ∀ x, ∃ p ∈ weightSpace A x, Q x = angleGate (coordinates A x) p)
    (h : PhaseHistory W (r.updated w u) g P Q x x M T n)
    {p m l : ℕ} (hp : 0 < p) (hn : n*(Fintype.card D).factorial = p*m)
    (B : (Op (SpaceAt x))ˣ) {d : ℂ} (hd : d ≠ 0)
    (hM : (M ^ (Fintype.card D).factorial) ^ l = d • ((B : Op (SpaceAt x)) ^ m))
    (hphase : ∀ z : PulledPhase A (r.updated w u) x P Q, ∃ c : ℂ,c ≠ 0 ∧
      z.operator^l = c • (if markedVisit p z.address then ↑B⁻¹ else 1)) :
    ∃ c : ℂ,c ≠ 0 ∧ T ^ ((Fintype.card D).factorial*l) = c • 1 := by
  obtain ⟨ps,c,hc,hps,hT⟩ := (h.power (Fintype.card D).factorial).pull_phases H w u ha hP hQ
  let F := fun z : PulledPhase A (r.updated w u) x P Q => (z.operator,markedVisit p z.address)
  let L := ps.map F
  have hcount : L.countP Prod.snd = m := by
    change (ps.map F).countP Prod.snd = m
    rw [List.countP_map]
    change ps.countP (markedVisit p ∘ PulledPhase.address) = m
    rw [← List.countP_map,hps,hn,count_marked_visits hp]
  have hcomm : ∀ z ∈ L, Commute (M^(Fintype.card D).factorial) z.1 := by
    intro z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
    exact h.original.travel.power_commutes_phases H w u ha hf q.toral
  have hpair : L.Pairwise (fun a b => Commute a.1 b.1) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_of_forall (fun a b => angleGate_commute (coordinates A x) a.angle b.angle)
  obtain ⟨j,hj,he⟩ := phase_cancellation L (M^(Fintype.card D).factorial) B l hpair hcomm
    (fun z hz => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz; exact hphase q)
    hd (by rw [hcount]; exact hM)
  have hProd : (L.map Prod.fst).prod = (ps.map PulledPhase.operator).prod := by
    rw [List.map_map]
    rfl
  have hTurn : Commute (M^(Fintype.card D).factorial) (L.map Prod.fst).prod :=
    Commute.list_prod_right _ _ (fun z hz => by obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz; exact hcomm q hq)
  refine ⟨c^l*j,mul_ne_zero (pow_ne_zero _ hc) hj,?_⟩
  rw [pow_mul,hT,← hProd,← hTurn.eq,smul_pow,he,smul_smul]

end Holant.Pauli.Sites.Selection
