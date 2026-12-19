import Holant.MachineLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Fixed powers of variable finite sets and access to individual digits. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {X : Type} {A B : X → Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem Unary.sum_fixed {J : Type} [Fintype J] {f : X → J → ℕ}
    (h : ∀ i, Unary ε ok enc (fun x => f x i)) :
    Unary ε ok enc (fun x => ∑ i, f x i) := by
  classical
  suffices ∀ s : Finset J, Unary ε ok enc (fun x => ∑ i ∈ s, f x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Unary.const (ε := ε) (ok := ok) enc 0)
  | @insert a s ha ih => simpa [ha] using (h a).add ih

namespace Index

def pair (e : Index A) (d : Index B) : Index (fun x => A x × B x) :=
  ⟨fun x => e.length x * d.length x,fun x =>
    ((e.slot x).prodCongr (d.slot x)).trans finProdFinEquiv⟩

def power (e : Index A) (n : ℕ) : Index (fun x => Fin n → A x) :=
  ⟨fun x => e.length x ^ n,fun x =>
    (Equiv.arrowCongr (Equiv.refl _) (e.slot x)).trans finFunctionFinEquiv⟩

variable {e : Index A} {d : Index B} {n : ℕ}

theorem pair_clock (h : e.Clock ε ok enc) (k : d.Clock ε ok enc) :
    (e.pair d).Clock ε ok enc := h.mul k

theorem power_clock (h : e.Clock ε ok enc) (n : ℕ) :
    (e.power n).Clock ε ok enc := h.pow n

theorem pair_item (k : d.Clock ε ok enc) (v : ∀ x, A x × B x) :
    (e.pair d).Item ε ok enc v ↔
      e.Item ε ok enc (fun x => (v x).1) ∧ d.Item ε ok enc (fun x => (v x).2) := by
  constructor
  · intro h
    have eq (x) := finProdFinEquiv.symm_apply_apply
      (e.slot x (v x).1,d.slot x (v x).2)
    exact ⟨(h.ordinal.div k).cong (fun x => congrArg (fun a => a.1.val) (eq x)),
      (h.ordinal.mod k).cong (fun x => congrArg (fun a => a.2.val) (eq x))⟩
  · exact fun h => h.2.ordinal.add (k.mul h.1.ordinal)

theorem power_item (h : e.Clock ε ok enc) (v : ∀ x, Fin n → A x) :
    (e.power n).Item ε ok enc v ↔ ∀ i, e.Item ε ok enc (fun x => v x i) := by
  constructor
  · intro hv i
    apply ((hv.ordinal.div (h.pow i.val)).mod h).cong
    intro x
    exact congrArg (fun f => (f i).val) (finFunctionFinEquiv.symm_apply_apply
      (fun j => e.slot x (v x j)))
  · intro hv
    exact Unary.sum_fixed (f := fun x i => (e.slot x (v x i)).val * e.length x ^ i.val)
      (fun i => (hv i).ordinal.mul (h.pow i.val))

end Index
end Holant.Oracle
