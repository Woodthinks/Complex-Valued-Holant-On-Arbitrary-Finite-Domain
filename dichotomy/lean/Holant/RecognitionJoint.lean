import Holant.RecognitionColumn
import Holant.RecognitionConnected
import Holant.RecognitionGadget
import Holant.BinaryRows

/-! One machine returns the structural column and the branch of the
dichotomy. Its two witness indices on failure refer to lists fixed
before the input number field and tables are supplied. They minimize
the two vertex counts separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Recognition
open Structure _root_.Holant.Directed
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

theorem LeastConnected.le_gadget {H : Instance F} (hc : LeastConnected H) (G : Gadget F)
    (hg : ¬ PassesBase G.eval) : H.vertices ≤ G.vertices := by
  obtain ⟨U,e,_,h⟩ := Many.failed_seal G hg
  obtain ⟨R⟩ := Many.representative_exists U
  exact (hc.2.2.2 U fun yes => (h R).2 (yes R (h R).1)).trans_eq e

local instance : Fintype Column :=
  Fintype.ofList [.P,.H,.Q,.T] (by intro c; cases c <;> simp)

abbrev Decision (m n : ℕ) := Column × Option (Fin m) × Option (Fin n)

def decisionCode {m n : ℕ} (d : Decision m n) : Word :=
  Encoding.unary (Fintype.equivFin (Decision m n) d).val

theorem decisionCode_injective (m n : ℕ) : Function.Injective (decisionCode (m := m) (n := n)) :=
  fun _ _ e => (Fintype.equivFin _).injective (Fin.ext (Encoding.unary_eq.mp e))

variable (F)

/-- One polynomial-time decision on presentations of a fixed format.
A hard answer returns a smallest bad four-port diagram and a smallest
bad connected base, both with their own hard cover problems. -/
def Classified : Prop :=
  ∃ (m n : ℕ) (G : Fin m → Gadget F) (H : Fin n → Instance F)
    (u : Input F → Option (Fin m)) (v : Input F → Option (Fin n)),
    InFP Input.word (fun a => decisionCode (column F a,u a,v a)) ∧
    ∀ a, InColumn a.language (column F a) ∧
      ((u a = none ∧ v a = none ∧ Passes a.language ∧ Easy a.language) ∨
        (∃ i j, u a = some i ∧ v a = some j ∧ column F a = .Q ∧
          ¬Passes a.language ∧ Difficult a.language ∧
          LeastGadget (a.gadget (G i)) ∧ LeastConnected (a.base (H j)) ∧
          (H j).vertices ≤ (G i).vertices))

theorem classified (full : FullDichotomy) : Classified F := by
  obtain ⟨m,G,u,ku,hu⟩ := select_gadget F
  obtain ⟨n,H,v,kv,_,hv⟩ := select_connected F
  have machine := (column_test F).map₂ (ku.map₂ kv Prod.mk) Prod.mk
  refine ⟨m,n,G,H,u,v,(machine.output decisionCode).inFP trivial,fun a =>
    ⟨in_column F a,?_⟩⟩
  by_cases h : Passes a.language
  · exact .inl ⟨(hu a).1.mpr h,(hv a).1.mpr h,h,(full D a.language).1 h⟩
  have hq := (column_partition _).unique (in_column F a) (BinaryFactors.failure_column h)
  cases eu : u a with
  | none => exact (h ((hu a).1.mp eu)).elim
  | some i =>
    cases ev : v a with
    | none => exact (h ((hv a).1.mp ev)).elim
    | some j =>
      have gi := (hu a).2 i eu
      have hj := (hv a).2 j ev
      exact .inr ⟨i,j,rfl,rfl,hq,h,restriction_hard gi.2.2.1,gi,hj,hj.le_gadget _ gi.1⟩

end Holant.Oracle.Recognition
