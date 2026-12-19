import Holant.MachineInput
import Holant.MachineRational
import Holant.MachineRobust
import Holant.RationalSize
import Holant.Dichotomy

/-!
# Exact bit reconstruction of a Holant output

Any polynomial bound on the number of corrupted primes suffices.
The reduction does not inspect the exceptional set. It computes the
actual target word, including canonical reduced rational coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.CRT
open Encoding Bounds Integral

variable {D X : Type} [DecidableEq D] [Fintype D] {F : Alphabet D}
variable {G : X → Instance F} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem answer_of_coordinates (T : Model F)
    (read : Builds ε ok enc (fun x => input (G x))) (pos : ∀ x, 0 < (G x).vertices)
    (hz : ∀ i, Signed ε ok enc (fun x => coordinate T (G x) i)) :
    Builds ε ok enc (fun x => target (G x)) := by
  apply Builds.vectorize (fun x i => rational (Coordinates.output (G x) i))
  intro i
  obtain ⟨u,hu⟩ := coordinate_expression T i
  obtain ⟨a,ha,c,hc⟩ := Coordinates.clear_rationals u
  have num := Signed.sum_fixed (f := fun x j => coordinate T (G x) j * c j)
    (fun j => (hz j).mul (.const _ _))
  have den := (Signed.const enc a).mul ((Signed.const enc T.denom).pow (Header.vertices read))
  apply (num.rational_write den).congr
  intro x
  rw [hu _ (pos x), linear_fraction c _ a _ ha u hc]

theorem coordinate_mod (T : Model F) (G : Instance F) (i : T.Index) (p : ℕ) (hp : p.Prime) :
    coordinate T G i ≡ (T.coefficient (T.residue G) i p : ℤ) [ZMOD (p : ℤ)] := by
  unfold coordinate Model.basis
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  exact Reconstruction.modularCoeff_correct T.monic (T.localValue G) i p hp.ne_zero

theorem from_samples (T : Model F)
    (read : Builds ε ok enc (fun x => input (G x))) (pos : ∀ x, 0 < (G x).vertices)
    (a : T.Index → X → ℕ → ℕ) (budget : Bound)
    (access : ∀ i, Binary ε ok (atPrime enc) (fun v => a i v.1 v.2.val))
    (correct : ∀ x, ∃ bad : Finset ℕ, bad.card ≤ budget.eval (G x).size ∧
      ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i, a i x p = T.coefficient (T.residue (G x)) i p) :
    Builds ε ok enc (fun x => target (G x)) := by
  have n := (Header.diagramSize read).add (.const _ 1)
  have b := (Unary.const enc (Fintype.card D + T.entryBound + T.mulBound)).mul n
  have k : Unary ε ok enc (fun x => budget.eval (G x).size) :=
    (Unary.const enc budget.coeff).mul (n.pow budget.degree)
  apply answer_of_coordinates T read pos
  intro i
  apply recover (a := a i) b k (access i)
  · intro x
    exact (coordinate_bound T (G x) (pos x) i).trans (radius_bound T (G x))
  · intro x
    obtain ⟨s,hs,good⟩ := correct x
    refine ⟨s,hs,?_⟩
    intro p hp hv
    rw [good p hp hv i]
    exact coordinate_mod _ _ _ _ hp

abbrev Positive (F : Alphabet D) := {G : Instance F // 0 < G.vertices}

abbrev positiveInput (G : Positive F) := input G.val

def OracleFree (_ : Answer) : Prop := True

theorem easy (T : Model F) (a : T.Index → Positive F → ℕ → ℕ) (budget : Bound)
    (access : ∀ i, Binary false OracleFree (atPrime positiveInput) (fun v => a i v.1 v.2.val))
    (correct : ∀ x : Positive F, ∃ bad : Finset ℕ, bad.card ≤ budget.eval x.val.size ∧
      ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i, a i x p = T.coefficient (T.residue x.val) i p) :
    Easy F := by
  have eval : Builds false OracleFree positiveInput (fun x : Positive F => target x.val) :=
    from_samples (G := Subtype.val) T (.identity _) Subtype.property a budget access correct
  have read : Builds false OracleFree input (fun G : Instance F => input G) := Builds.identity _
  apply Computes.inFP
  apply (Header.vertices (G := id) read).zero.casesOn
  intro p
  by_cases e : p
  · apply (Builds.const _ (answer ((Coordinates.basis F).equivFun 1))).congr
    intro x
    have v : Coordinates.value x.val = 1 :=
      Subtype.ext (empty_partition x.val (Eq.mpr x.property e))
    rw [target,Coordinates.output,v]
  · let lift := fun x : {G : Instance F // (G.vertices = 0) = p} =>
      (⟨x.val,Nat.pos_of_ne_zero (fun h => e (Eq.mp x.property h))⟩ : Positive F)
    exact eval.pullback lift

end Holant.Oracle.CRT
