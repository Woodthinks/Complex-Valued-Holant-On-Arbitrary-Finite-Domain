import Holant.ClassicalSiteColumn
import Holant.ClassicalSiteReady

/-!
# Exact contraction in classical and virtual coordinates

Both local and edge factors are retained. All labels run independently
at each incidence before enforcing the edge equalities, and all
normalizations used in the cut proof have disappeared from the value.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites.Selection

open Conditional Replay Slot Change

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} (W : N.Selection)

abbrev Index (p : Σ v, I v) := (W.item p).Index
abbrev column (p : Σ v, I v) : Matrix (B p) (W.Index p) ℂ := (W.item p).column
abbrev Keys := ∀ v, W.LabelsAt v
abbrev Residual (a : W.Keys) := ∀ v, Config (W.Row v (a v))

def unpack : Assignment I W.Index ≃ Σ a : W.Keys, W.Residual a where
  toFun y := ⟨fun v i => (y v i).1,fun v j => (y v j.1).2 j.2⟩
  invFun z v i := ⟨z.1 v i,fun j => z.2 v ⟨i,j⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def combined : LocalKet I W.Index :=
  fun v => (kron (X := Local I B v) (Y := Local I W.Index v)
    (fun i => W.column ⟨v,i⟩))ᴴ *ᵥ N.ket v

theorem restore (v : V) :
    kron (X := Local I B v) (Y := Local I W.Index v) (fun i => W.column ⟨v,i⟩)
      *ᵥ W.combined v = N.ket v := by
  apply Change.restore
  intro i
  rw [column,Profile.projection]
  exact (N.supports_rho ⟨v,i⟩).fixed

theorem local_value (v : V) (a : W.Keys) (x : W.Residual a) :
    W.combined v ((W.unpack.symm ⟨a,x⟩) v) = W.ket v (a v) (x v) := rfl

def letters (a : W.Keys) (x : W.Residual a) (p : Σ v, I v) :
    Config ((W.item p).L.T (a p.1 p.2)) := fun i => x p.1 ⟨p.2,i⟩

def term (a : W.Keys) (x : W.Residual a) :=
  (∏ v, W.ket v (a v) (x v)) *
    ∏ t : N.Sources,
      if HEq (a t.val.1 t.val.2) (a (N.σ t.val).1 (N.σ t.val).2) ∧
        HEq (W.letters a x t.val) (W.letters a x (N.σ t.val)) then (1 : ℂ) else 0

theorem value [DecidableEq V] [∀ p, DecidableEq (B p)] :
    N.value = ∑ a : W.Keys, ∑ x : W.Residual a, W.term a x := by
  rw [N.contraction_eq W.column W.combined W.restore,contraction]
  rw [← W.unpack.symm.sum_comp,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  unfold term
  apply congrArg ((∏ v, W.ket v (a v) (x v)) * ·)
  refine Finset.prod_congr rfl fun t _ => ?_
  exact Profile.dual (W.item t.val) (W.item (N.σ t.val)) (W.dual t)
    (row (W.unpack.symm ⟨a,x⟩) t.val) (row (W.unpack.symm ⟨a,x⟩) (N.σ t.val))

end Sites.Selection

end Holant.Pauli

