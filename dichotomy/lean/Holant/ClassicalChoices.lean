import Holant.ClassicalPanelSites

/-!
# Contracting independent incidence labels

A local table is restricted on the entire Cartesian product of its
incident block labels, including choices giving zero. The contraction
identifies both labels and within-block coordinates only across actual
opposite incidences.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Sites

open Conditional Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

abbrev Block (p : Σ v, I v) := Fin (N.labels p).reg.n
abbrev Slot (p : Σ v, I v) (a : N.Block p) := Fin ((N.labels p).reg.frame.n a)
abbrev Index (p : Σ v, I v) := (N.labels p).reg.frame.Index

def column (p : Σ v, I v) : Matrix (B p) (N.Index p) ℂ := (N.labels p).reg.frame.U

theorem column_iso (p : Σ v, I v) : (N.column p)ᴴ * N.column p = 1 :=
  (N.labels p).reg.frame.isometry (N.labels p).reg.finest.1.sectors

theorem column_proj (p : Σ v, I v) : N.column p * (N.column p)ᴴ = N.active p :=
  (N.labels p).reg.sum.trans (N.labels p).fixed

def combined : LocalKet I N.Index :=
  fun v => (kron (X := Local I B v) (Y := Local I N.Index v)
    (fun i => N.column ⟨v,i⟩))ᴴ *ᵥ N.ket v

theorem combined_restore (v : V) :
    kron (X := Local I B v) (Y := Local I N.Index v) (fun i => N.column ⟨v,i⟩)
      *ᵥ N.combined v = N.ket v := by
  classical
  apply Change.restore
  intro i
  rw [N.column_proj]
  exact (N.supports_rho ⟨v,i⟩).fixed

def Labels.code {N : Sites S I B} {p : Σ v, I v} (R : N.Labels p) (j : R.reg.frame.Index) :=
  (j.1.val,j.2.val)

theorem code_injective {p : Σ v, I v} (L : N.Labels p) : Function.Injective L.code := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hi : i = j := Fin.ext (congrArg Prod.fst he)
  subst j
  have hu : u = v := Fin.ext (congrArg Prod.snd he)
  rw [hu]

theorem dual_inner (t : N.Sources) (L : N.Labels t.val) (R : N.Labels (N.σ t.val))
    (he : R = L.reverse (t := t)) (i : L.reg.frame.Index) (j : R.reg.frame.Index) :
    (∑ x, L.reg.frame.U x i * R.reg.frame.U (N.e t.val x) j) =
      if L.code i = R.code j then 1 else 0 := by
  subst R
  change L.reg.frame.Index at j
  have he' (x : B t.val) :
      (L.reverse (t := t)).reg.frame.U (N.e t.val x) j = star (L.reg.frame.U x j) :=
    reverse_entry (N.e t.val) (L.reg.frame.inc j.1) x j.2
  have hu : (∑ x, L.reg.frame.U x i * (L.reverse (t := t)).reg.frame.U (N.e t.val x) j) =
      (L.reg.frame.Uᴴ * L.reg.frame.U) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [he',Matrix.conjTranspose_apply,mul_comm]
  rw [hu,L.reg.frame.isometry L.reg.finest.1.sectors,Matrix.one_apply]
  change (if j = i then (1 : ℂ) else 0) = if L.code i = L.code j then 1 else 0
  simp only [(N.code_injective L).eq_iff,eq_comm (a := j)]

theorem delta_both (t : N.Sources) (i : N.Index t.val) (j : N.Index (N.σ t.val)) :
    N.bond N.column t i j = if (i.1.val,i.2.val) = (j.1.val,j.2.val) then 1 else 0 :=
  N.dual_inner t _ _ (N.labels_dual t) i j

abbrev LabelsAt (v : V) := Config (Local I N.Block v)

abbrev Runs (v : V) (a : N.LabelsAt v) := ∀ i, N.Slot ⟨v,i⟩ (a i)

def localComponent (v : V) (a : N.LabelsAt v) : N.Runs v a → ℂ :=
  fun x => N.combined v (fun i => ⟨a i,x i⟩)

abbrev Keys := Assignment I N.Block

abbrev Residual (a : N.Keys) := ∀ v, N.Runs v (a v)

def unpack : Assignment I N.Index ≃ Σ a : N.Keys, N.Residual a where
  toFun y := ⟨fun v i => (y v i).1,fun v i => (y v i).2⟩
  invFun z v i := ⟨z.1 v i,z.2 v i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def labelWeight (a : N.Keys) : ℂ :=
  ∏ t : N.Sources, if (row a t.val).val = (row a (N.σ t.val)).val then 1 else 0

def blockValue [DecidableEq V] (a : N.Keys) : ℂ :=
  ∑ x : N.Residual a, (∏ v, N.localComponent v (a v) (x v)) *
    ∏ t : N.Sources, if (x t.val.1 t.val.2).val = (x (N.σ t.val).1 (N.σ t.val).2).val then 1 else 0

theorem edge_factor (a : N.Keys) (x : N.Residual a) :
    (∏ t, N.bond N.column t (row (N.unpack.symm ⟨a,x⟩) t.val)
      (row (N.unpack.symm ⟨a,x⟩) (N.σ t.val))) =
      N.labelWeight a * ∏ t : N.Sources,
        if (x t.val.1 t.val.2).val = (x (N.σ t.val).1 (N.σ t.val).2).val then 1 else 0 := by
  rw [labelWeight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [N.delta_both]
  change (if ((row a t.val).val,(x t.val.1 t.val.2).val) =
    ((row a (N.σ t.val)).val,(x (N.σ t.val).1 (N.σ t.val).2).val) then (1 : ℂ) else 0) = _
  by_cases he : (row a t.val).val = (row a (N.σ t.val)).val <;> simp [he]

theorem value_finest [DecidableEq V] [∀ p, DecidableEq (B p)] :
    N.value = ∑ a : N.Keys, N.labelWeight a * N.blockValue a := by
  rw [N.contraction_eq N.column N.combined N.combined_restore,contraction]
  rw [← N.unpack.symm.sum_comp,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [blockValue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [N.edge_factor,mul_left_comm]
  rfl

end Sites

end Holant.Pauli

