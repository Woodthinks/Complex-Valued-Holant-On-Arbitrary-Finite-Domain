import Holant.ClassicalContraction

/-!
# A common oriented support basis

One representative per edge suffices. At the opposite incidence we
take its exact dual. Restriction to these subspaces turns every edge
back into a Kronecker delta and preserves the full complex value.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Sites

open Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] [DecidableEq V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

def sideCore : ∀ t, N.Core (N.sides t)
  | .inl s => N.core s.val
  | .inr s => (N.core s.val).dual

def oriented : ∀ p, N.Core p := Equiv.piCongrLeft N.Core N.sides N.sideCore

omit [DecidableEq V] in
theorem oriented_side (t : N.Sources ⊕ N.Sources) :
    N.oriented (N.sides t) = N.sideCore t :=
  congrFun ((Equiv.piCongrLeft N.Core N.sides).symm_apply_apply N.sideCore) t

omit [DecidableEq V] in
theorem oriented_dual (t : N.Sources) :
    N.oriented (N.σ t.val) = (N.oriented t.val).dual := by
  have hl : N.oriented t.val = N.core t.val := N.oriented_side (.inl t)
  rw [hl]
  exact N.oriented_side (.inr t)

omit [Fintype V] [DecidableEq V] in
theorem core_edge {p : Σ v, I v} (F : N.Core p) (G : N.Core (N.σ p)) (h : G = F.dual)
    (i : Fin F.n) (j : Fin G.n) :
    (∑ x, F.inc x i * G.inc (N.e p x) j) = if i.val = j.val then 1 else 0 := by
  subst G
  change Fin F.n at j
  have he : (∑ x, F.inc x i * F.dual.inc (N.e p x) j) = (F.incᴴ * F.inc) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [Core.dual_entry,Matrix.conjTranspose_apply,mul_comm]
  rw [he,F.iso,Matrix.one_apply]
  congr 1
  exact propext ⟨fun h => congrArg Fin.val h.symm,fun h => (Fin.ext h).symm⟩

abbrev Kept (p : Σ v, I v) := Fin (N.oriented p).n

def inclusion (p : Σ v, I v) : Matrix (B p) (N.Kept p) ℂ := (N.oriented p).inc

def localMap (v : V) : Matrix (Config (Local I B v)) (Config (Local I N.Kept v)) ℂ :=
  kron (fun i => N.inclusion ⟨v,i⟩)

def activeKet : LocalKet I N.Kept :=
  fun v => (N.localMap v)ᴴ *ᵥ N.ket v

omit [DecidableEq V] in
theorem local_restore (v : V) :
    N.localMap v *ᵥ N.activeKet v = N.ket v := by
  classical
  exact Change.restore _ (fun i => N.inclusion ⟨v,i⟩)
    (fun i => (N.oriented ⟨v,i⟩).active)

omit [DecidableEq V] in
theorem active_live (v : V) : N.activeKet v ≠ 0 := by
  intro h
  have he := N.local_restore v
  rw [h,Matrix.mulVec_zero] at he
  exact N.live v he.symm

omit [DecidableEq V] in
theorem edge_delta (t : N.Sources) (i : N.Kept t.val) (j : N.Kept (N.σ t.val)) :
    N.bond N.inclusion t i j = if i.val = j.val then 1 else 0 :=
  N.core_edge _ _ (N.oriented_dual t) i j

def activeValue :=
  ∑ y : Assignment I N.Kept, (∏ v, N.activeKet v (y v)) *
    ∏ t : N.Sources, if (row y t.val).val = (row y (N.σ t.val)).val then (1 : ℂ) else 0

theorem value_active [∀ p, DecidableEq (B p)] : N.value = N.activeValue := by
  rw [N.contraction_eq N.inclusion N.activeKet N.local_restore]
  simp only [contraction,N.edge_delta,activeValue]

end Sites

end Holant.Pauli

