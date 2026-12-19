import Holant.ScalarIncidenceAngles
import Holant.ScalarToralShift

/-! Place the positive-end phase corrections in their original toral
spaces. A vertex phase can use any of the vertex's physical incidences. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Finset Channel Cook.Directed Change Gauge
open Channel.Filtration.Physical (Input)
open Channel.Filtration.Local (Directions)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) {f : Input ℂ D I}

theorem wireLabel_head (e : C) (j : W.J (headAt pin e)) : B.wireLabel e false j = j := by
  apply eq_of_heq
  exact (cast_heq _ _).trans ((B.rename (headAt pin e)).on_block j)

def positiveAngle (a : ∀ e,W.J (headAt pin e) → ℝ) (q : Σ v,I v) (j : W.J q) : ℝ :=
  if (pin q).2 = false then B.incidenceAngle a q j else 0

theorem positiveAngle_mem (a : ∀ e,W.J (headAt pin e) → ℝ)
    (ha : ∀ e,a e ∈ W.block r (headAt pin e)) (q : Σ v,I v) :
    B.positiveAngle a q ∈ W.block r q := by
  obtain ⟨⟨e,side⟩,rfl⟩ := pin.symm.surjective q
  cases side
  · have he : B.positiveAngle a (headAt pin e) = a e := by
      funext j
      simp only [positiveAngle,pin.apply_symm_apply,ite_true,B.incidenceAngle_wire,B.wireLabel_head]
    rw [he]
    exact ha e
  · have he : B.positiveAngle a (pin.symm (e,true)) = 0 := by
      funext j
      simp [positiveAngle]
    rw [he]
    exact Submodule.zero_mem _

def vertexAngle (c : V → ℝ) (v : V) (i : I v) : ℝ :=
  if h : Nonempty (I v) then if i = h.some then c v else 0 else 0

omit [Fintype V] in
theorem sum_vertexAngle (c : V → ℝ) (v : V) :
    (∑ i : I v,vertexAngle c v i) = if Nonempty (I v) then c v else 0 := by
  by_cases h : Nonempty (I v)
  · simp [vertexAngle,h]
  · simp [vertexAngle,h]

omit [DecidableEq D] in
theorem const_block (q : Σ v,I v) (c : ℝ) : (fun _ => c) ∈ W.block r q :=
  ⟨fun _ => c,r.const_direction c,fun _ _ _ _ => rfl⟩

theorem phase_directions (a : ∀ e,W.J (headAt pin e) → ℝ)
    (ha : ∀ e,a e ∈ W.block r (headAt pin e)) (c : V → ℝ) :
    ∃ (u : ∀ v,Directions (r.localDirections v)) (α : ∀ q,W.J q → ℝ),
      (∀ v i,r.compatible (W.item ⟨v,i⟩) (u v i).val (α ⟨v,i⟩)) ∧
      ∀ v (j : Occupied W f v), (∑ i,α ⟨v,i⟩ (j.val i)) =
        (B.branchNetwork f).pull false a ⟨v,j⟩ + if Nonempty (I v) then c v else 0 := by
  let α (q : Σ v,I v) (j : W.J q) := B.positiveAngle a q j + vertexAngle c q.1 q.2
  have hα (q : Σ v,I v) : α q ∈ W.block r q :=
    Submodule.add_mem _ (B.positiveAngle_mem a ha q) (const_block q _)
  choose z hz he using hα
  refine ⟨fun v i => ⟨z ⟨v,i⟩,hz ⟨v,i⟩⟩,α,fun v i => he ⟨v,i⟩,fun v j => ?_⟩
  simp only [α,Finset.sum_add_distrib,positiveAngle,B.pull_incidenceAngle,sum_vertexAngle]

end Holant.Pauli.Sites.Selection.Plan.Viewed
