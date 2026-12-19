import Holant.LinearProgramInput
import Holant.MachineQuotient

/-! Extracting a rational coordinate from the solver's output. -/
set_option autoImplicit false
namespace Holant.Oracle.LP
open Encoding
variable {X : Type} {enc : X → Word} {ε : Bool} {ok : Answer → Prop}

theorem skip_records (l : List Word) (i : ℕ) :
    (records (l.drop i)).length ≤ (records l).length := by
  induction i generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons,records,List.length_cons,push_length]
      have h := ih l
      omega

theorem next_record (l : List Word) {i : ℕ} (hi : i < l.length) :
    (records (l.drop i)).drop 1 = push l[i] (records (l.drop (i+1))) := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem fetch {l : X → List Word} {i : X → ℕ} (hi : Unary ε ok enc i)
    (lt : ∀ x, i x < (l x).length) (h : Builds ε ok enc (fun x => records (l x))) :
    Builds ε ok enc (fun x => (l x)[i x]'(lt x)) := by
  have g : Builds ε ok enc (fun x => records ((l x).drop (i x))) := by
    apply Builds.scan (fun x t => records ((l x).drop t)) hi
      (h.congr (fun _ => by rw [List.drop_zero])) ?_ h.length (fun x t _ => skip_records _ _)
    intro Y code a k hk _ _ hs
    have he (y : Y) := (hk y).trans (lt (a y))
    have ht := (hs.drop (.const _ 1)).congr (fun y => next_record _ (he y))
    exact ht.snd
  exact ((g.drop (.const _ 1)).congr (fun x => next_record _ (lt x))).fst

namespace Solver
variable (s : Solver) {n : X → ℕ} {y : (x : X) → Fin (n x) → ℚ}
variable {q : X → ℚ}

theorem extract (h : Builds ε ok enc (fun x => result (some (y x)))) (j : ∀ x, Fin (n x))
    (hj : Unary ε ok enc (fun x => (j x).val)) :
    Builds ε ok enc (fun x => rat (y x (j x))) := by
  have v : Builds ε ok enc (fun x => array (fun i => rat (y x i))) :=
    (h.drop (.const _ 1)).congr (fun _ => rfl)
  apply (fetch hj (l := fun x => List.ofFn (fun i => rat (y x i)))
    (fun x => by simp) v).congr
  intro x
  simp

include s in
theorem num (h : Builds ε ok enc (fun x => rat (q x))) (hn : ∀ x, 0 ≤ q x) :
    Binary ε ok enc (fun x => (q x).num.toNat) := by
  have u : Binary ε ok enc (fun x => Equiv.intEquivNat (q x).num) := s.numerator.read q h
  apply (u.div (.const _ 2)).cong
  intro x
  have a : 0 ≤ (q x).num := Rat.num_nonneg.mpr (hn x)
  cases e : (q x).num with
  | ofNat n =>
    rw [show Equiv.intEquivNat (.ofNat n) = 2*n from rfl]
    change 2*n/2 = n
    omega
  | negSucc n => omega

end Solver

namespace Provided
variable {d : X → System} (h : Provided ε ok enc d)
include h

theorem component (s : Solver) {y : (x : X) → Fin (d x).cols → ℚ}
    (hy : ∀ x, s.solve (d x) = some (y x)) (j : ∀ x, Fin (d x).cols)
    (hj : Unary ε ok enc (fun x => (j x).val)) :
    Binary ε ok enc (fun x => (y x (j x)).num.toNat) ∧
    Binary ε ok enc (fun x => (y x (j x)).den) := by
  have e := Solver.extract (y := y) ((h.solve s).congr (fun x => congrArg result (hy x))) j hj
  exact ⟨s.num e (fun x => ((s.feasible (hy x)).2 _).1),s.denominator.read _ e⟩

end Provided
end Holant.Oracle.LP
