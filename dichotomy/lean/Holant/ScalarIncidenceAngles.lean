import Holant.ScalarSectorGauge

/-! Changing from the edge incidence order to the vertex incidence order
preserves the paired scalar phases of the original branch network. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical

variable {V : Type} {I A : V → Type} [Fintype V] [∀ v,Fintype (I v)] [∀ v,Fintype (A v)]

theorem sum_incidence_letter (z : ∀ q : Σ v,I v,A q.1 → ℝ) (v : V) (x : A v) :
    (∑ q : Σ v,I v, ∑ y : A q.1, letter (Sigma.mk v x) ⟨q.1,y⟩ • z q y) =
      ∑ i : I v,z ⟨v,i⟩ x := by
  rw [Fintype.sum_sigma]
  refine (Finset.sum_eq_single_of_mem v (Finset.mem_univ _) ?_).trans ?_
  · intro u _ hu
    exact sum_eq_zero fun i _ => sum_eq_zero fun y _ => by
      have he : (Sigma.mk u y : Cell A) ≠ ⟨v,x⟩ := fun h => hu (congrArg Sigma.fst h)
      change letter (Sigma.mk v x) ⟨u,y⟩ • z ⟨u,i⟩ y = 0
      simp [letter,he]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [letter]
  · intro y _ hy
    have he : (Sigma.mk v y : Cell A) ≠ ⟨v,x⟩ := fun h => hy (Sigma.mk.inj_iff.mp h).2.eq
    change letter (Sigma.mk v x) ⟨v,y⟩ • z ⟨v,i⟩ y = 0
    simp [letter,he]

end Holant.PhaseFlow

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Finset Channel Cook.Directed Change Gauge
open Channel.Filtration.Physical Channel.Filtration.ReplayOp PhaseFlow
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) {f : Input ℂ D I}

def incidenceAngle (a : ∀ c,W.J (headAt pin c) → ℝ) (q : Σ v,I v) (j : W.J q) : ℝ :=
  a (pin q).1 ((B.rename q).block j)

theorem incidenceAngle_wire (a : ∀ c,W.J (headAt pin c) → ℝ) (e : C) (side : Bool)
    (j : W.J (pin.symm (e,side))) :
    B.incidenceAngle a (pin.symm (e,side)) j = a e (B.wireLabel e side j) := by
  let c := (pin (pin.symm (e,side))).1
  have he : c = e := congrArg Prod.fst (pin.apply_symm_apply (e,side))
  have h : (⟨c,(B.rename (pin.symm (e,side))).block j⟩ : Σ c,W.J (headAt pin c)) =
      ⟨e,B.wireLabel e side j⟩ := by
    apply Sigma.ext he
    exact (cast_heq (congrArg (fun c => W.J (headAt pin c)) he) _).symm
  exact congrArg (fun z : Σ c,W.J (headAt pin c) => a z.1 z.2) h

theorem pull_incidenceAngle (a : ∀ c,W.J (headAt pin c) → ℝ) (side : Bool) (v : V)
    (j : Occupied W f v) :
    (B.branchNetwork f).pull side a ⟨v,j⟩ =
      ∑ i, if (pin ⟨v,i⟩).2 = side then B.incidenceAngle a ⟨v,i⟩ (j.val i) else 0 := by
  let z (q : Σ v,I v) (x : Occupied W f q.1) :=
    if (pin q).2 = side then B.incidenceAngle a q (x.val q.2) else 0
  rw [← sum_incidence_letter z v j,← pin.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  cases side <;> simp only [z,pin.apply_symm_apply,incidenceAngle_wire,
    Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,zsmul_zero,Finset.sum_const_zero,
    zero_add,add_zero,branchNetwork] <;> rfl

theorem exponent_pull (a : ∀ c,W.J (headAt pin c) → ℝ) (v : V) (j : Occupied W f v)
    (x : Config (W.Row v j.val)) :
    angleExponent pin (P.sectorAngle a) v (B.word v j.val x) =
      (B.branchNetwork f).pull false a ⟨v,j⟩ - (B.branchNetwork f).pull true a ⟨v,j⟩ := by
  rw [B.pull_incidenceAngle,B.pull_incidenceAngle,← Finset.sum_sub_distrib,angleExponent]
  refine Finset.sum_congr rfl fun i _ => ?_
  let q := Sigma.mk v i
  change (if (pin q).2 then -P.sectorAngle a (pin q).1 (B.word v j.val x i)
      else P.sectorAngle a (pin q).1 (B.word v j.val x i)) = _
  rw [B.sectorAngle_word]
  change (if (pin q).2 then -B.incidenceAngle a q (j.val i) else B.incidenceAngle a q (j.val i)) =
    (if (pin q).2 = false then B.incidenceAngle a q (j.val i) else 0) -
      let _ := q; (if (pin q).2 = true then B.incidenceAngle a q (j.val i) else 0)
  cases (pin q).2 <;> simp

end Holant.Pauli.Sites.Selection.Plan.Viewed
