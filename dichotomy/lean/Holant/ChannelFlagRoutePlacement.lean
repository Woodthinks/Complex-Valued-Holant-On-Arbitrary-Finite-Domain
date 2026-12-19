import Holant.ChannelFlagEmpiricalRouteForms
import Holant.ClassicalRoutePlacedFrames
import Holant.ClassicalRouteComponent
import Holant.ClassicalRouteRegisteredPhase

/-! Place the empirical scan in physical opposite frames retaining all
registered Pauli calibrations. On the selected unregistered orientation,
the actual pure path coefficients are entries from the finite menu up to
one nonzero scale. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

abbrev sourceSide (N : Sites S I (fun _ => D)) (p : Σ v,I v) : Prop := (N.sides.symm p).isLeft = true

theorem Wire.sourceSide {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : W.Wire x y M) :
    sourceSide N y.1 ↔ ¬sourceSide N x.1 := by
  cases g with
  | forward t a =>
    change (N.sides.symm (N.sides (.inr t))).isLeft = true ↔ ¬(N.sides.symm (N.sides (.inl t))).isLeft = true
    simp
  | backward t a =>
    change (N.sides.symm (N.sides (.inl t))).isLeft = true ↔ ¬(N.sides.symm (N.sides (.inr t))).isLeft = true
    simp

end Holant.Pauli.Sites.Selection

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Slot.Toral
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

theorem place_route_forms {scale e : ℕ} (hscale : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) {M K : FiniteForm.Menu}
    (hK : FiniteForm.Enough K (Fintype.card D))
    (hM : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y], Fintype.card Y ≤ Fintype.card D →
      FiniteForm.ProjectiveCover M Y (periodOrder D scale e)) :
    ∃ (θ : s.PhaseTables) (P : s.Placed K) (keep : s.Selection.Point → Prop),
      s.Selection.Period (s.r.updated s.adjusted θ) (periodOrder D scale e) ∧
      (∀ x, keep (s.Selection.peer x) ↔ ¬keep x) ∧
      (∀ (x y : s.Selection.Point) (T : Matrix (SpaceAt x) (SpaceAt y) ℂ),
        ¬s.Selection.witnessed x → ¬s.Selection.witnessed y →
        s.Selection.Travel (s.r.updated s.adjusted θ) x y T → (keep x ↔ keep y)) ∧
      ∀ (x y : s.Selection.Point) (T : Matrix (SpaceAt x) (SpaceAt y) ℂ),
        ¬s.Selection.witnessed x → ¬s.Selection.witnessed y → keep x →
        s.Selection.Travel (s.r.updated s.adjusted θ) x y T → ∃ c : ℂ,c ≠ 0 ∧
          ∀ u v, (c • ((chosen P.slots x).val * T * (chosen P.slots y).valᴴ)) u v ∈ M.values := by
  obtain ⟨θ,hθ,F,hF,hForms⟩ := s.phase_route_forms hscale he hbound hM
  let flat := s.flat θ
  let f := s.r.updated s.adjusted θ
  obtain ⟨dir,hdir,hPath⟩ := Unregistered.choose_direction (he := fun _ => rfl) d.valid flat (s.phased_supports θ)
    (s.phased_recurrent θ) (s.full.rotated s.diagonal d.valid θ s.adjusted)
  let keep (x : s.Selection.Point) : Prop := if h : s.Selection.hit f x then sourceSide d.sites x.1 else dir ⟨x,h⟩
  have hkeep (x : s.Selection.Point) : keep (s.Selection.peer x) ↔ ¬keep x := by
    obtain ⟨U,g⟩ := to_peer x
    by_cases hx : s.Selection.hit f x
    · have hy := (g.hit f).mp hx
      simpa only [keep,dite_eq_left hx,dite_eq_left hy] using g.sourceSide
    have hy := mt (g.hit f).mpr hx
    have eq : Unregistered.peerState (⟨x,hx⟩ : s.unregistered θ) = ⟨s.Selection.peer x,hy⟩ := Subtype.ext rfl
    have hr := hdir ⟨x,hx⟩
    rw [eq] at hr
    simpa only [keep,dite_eq_right hx,dite_eq_right hy] using hr
  obtain ⟨charts,hCharts⟩ := s.calibrate hK
  let C := calibratedSlots s.diagonal charts
  have hit_of_not_witnessed (x : s.Selection.Point) (hx : ¬s.Selection.witnessed x) : ¬s.Selection.hit f x :=
    fun h => hx (hit_witnessed d.valid flat x h)
  let abs (x : s.unregistered θ) : Rot (SpaceAt x.val) := F x * (coordinates s.diagonal x.val)⁻¹
  let candidate (x : s.Selection.Point) : Rot (SpaceAt x) :=
    if hx : s.Selection.witnessed x then chosen C x else abs ⟨x,hit_of_not_witnessed x hx⟩
  let B : s.Selection.Slots := fun p j i => candidate ⟨p,j,i⟩
  have candidate_marked (x : s.Selection.Point) (hx : s.Selection.witnessed x) : candidate x = chosen C x := dite_eq_left hx
  have candidate_pure (x : s.Selection.Point) (hx : ¬s.Selection.witnessed x) :
      candidate x = abs ⟨x,hit_of_not_witnessed x hx⟩ := dite_eq_right hx
  have hB (x : s.Selection.Point) : readsPoint s.diagonal x (chosen B x) := by
    change readsPoint s.diagonal x (candidate x)
    by_cases hx : s.Selection.witnessed x
    · rw [candidate_marked x hx]
      exact calibratedSlots_reads s.diagonal charts d.valid x.1 x.2.1 x.2.2
    rw [candidate_pure x hx]
    exact absolute_reads (hF ⟨x,hit_of_not_witnessed x hx⟩)
  have hMarked (x : s.Selection.Point) (hx : s.Selection.witnessed x) :
      chosen B x = (charts x.1).U x.2.1 x.2.2 hx := by
    change candidate x = _
    rw [candidate_marked x hx]
    exact calibratedSlots_marked s.diagonal charts x hx
  obtain ⟨U,hU,ho,hm,hAgree⟩ := extend_calibrated_frames B s.dual charts hCharts keep hkeep
    (fun x _ => hB x) (fun x hx _ => hMarked x hx)
  obtain ⟨P⟩ := Pauli.Sites.Selection.plan U pin d.aligned d.valid hU
  obtain ⟨viewed,_⟩ := P.view rfl (fun _ => rfl) s.dual ho s.adjusted 0
  let placed : s.Placed K := ⟨charts,hCharts,U,hU,ho,hm,P,viewed⟩
  have hKeepTravel (x y : s.Selection.Point) (T : Matrix (SpaceAt x) (SpaceAt y) ℂ)
      (hx : ¬s.Selection.witnessed x) (hy : ¬s.Selection.witnessed y) (h : s.Selection.Travel f x y T) :
      keep x ↔ keep y := by
    simp only [keep,dite_eq_right (hit_of_not_witnessed x hx),dite_eq_right (hit_of_not_witnessed y hy)]
    exact hPath ⟨x,hit_of_not_witnessed x hx⟩ ⟨y,hit_of_not_witnessed y hy⟩ T h
  refine ⟨θ,placed,keep,hθ,hkeep,hKeepTravel,?_⟩
  intro x y T hx hy hChosen hT
  let x' : s.unregistered θ := ⟨x,hit_of_not_witnessed x hx⟩
  let y' : s.unregistered θ := ⟨y,hit_of_not_witnessed y hy⟩
  have hx' : dir x' := by simpa only [keep,dite_eq_right (hit_of_not_witnessed x hx)] using hChosen
  have hy' := (hPath x' y' T hT).mp hx'
  have hPicked : keep y := by simpa only [keep,dite_eq_right (hit_of_not_witnessed y hy)] using hy'
  have eX : chosen U x = abs x' := by
    rw [hAgree x hChosen]
    change candidate x = _
    exact candidate_pure x hx
  have eY : chosen U y = abs y' := by
    rw [hAgree y hPicked]
    change candidate y = _
    exact candidate_pure y hy
  obtain ⟨c,hc,hC⟩ := hForms x' y' T hT
  refine ⟨c,hc,?_⟩
  change ∀ u v, (c • ((chosen U x).val * T * (chosen U y).valᴴ)) u v ∈ M.values
  rw [eX,eY]
  change ∀ u v, (c • (((F x').val * (coordinates s.diagonal x).valᴴ) * T *
    ((F y').val * (coordinates s.diagonal y).valᴴ)ᴴ)) u v ∈ M.values
  simpa only [routeFrame,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using hC

end Holant.Many.Restart.EmpiricalScan
