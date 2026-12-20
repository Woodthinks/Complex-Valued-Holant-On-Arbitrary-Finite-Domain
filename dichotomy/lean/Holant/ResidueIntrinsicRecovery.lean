import Holant.ResidueIntrinsicLines
import Holant.ResidueIntrinsicSeed

/-! An exact criterion for the unlabelled row search. The input
contains the ket. The complex row and the dual enter only in the proof. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open Matrix Channel Bundle Oracle.Chart
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {f : Config D → ℂ} {h : Ready f} {j : I} {s : Finset I}
  {x : Config D → K}
open Oracle.Chart.Intrinsic
variable {J : I → Type} [∀ i,Fintype (J i)]
  {L : Letters D J K h.Free} {y : Config D → K}

omit [(i : I) → DecidableEq (D i)] in
theorem Circuit.has_member (c : h.Circuit j s) : s.Nonempty := by
  by_contra empty
  have eq := Finset.not_nonempty_iff_eq_empty.mp empty
  have drop := h.ranks.drops c.dimension c.dependent
  rw [eq] at drop
  exact (h.ranks.grows c.dimension (h.ranks.independent_empty j)).not_ge drop.le

structure Recovery (h : Ready f) (L : Letters D J K h.Free) (x y : Config D → K) where
  law : TraceLaws L x y
  rigid : ∀ s : Finset I,(∀ i ∈ s,h.Free i) → (reduced f (view D s)).PosDef → law.Rigid s
  split : ∀ j,h.Free j → 1 < h.ranks.dim j → ∀ s : Finset I,j ∉ s →
    (∀ i ∈ s,h.Free i) → h.ranks.independent j s → law.Independent j s
  partner : ∀ j s,h.Circuit j s → ∀ a : J j,∃ B : ∀ i,EndAt D K i,
    (∀ i,i ∉ s → B i = 1) ∧ (∀ i,i ∈ s → L.Line i (B i)) ∧
    Related (k := K) (act x j (L.U j a)) (Weyl.kron B *ᵥ x)

namespace Recovery
variable (R : Recovery h L x y)

theorem one_full (fj : h.Free j) : R.law.Rigid {j} :=
  R.rigid {j} (by simpa using fj) (reduced_posDef f (one D j) _ (h.full j))

include R in
theorem faithful (fj : h.Free j) (A : EndAt D K j) (zero : act x j A = 0) : A = 0 :=
  R.law.faithful (R.one_full fj) fj (zero.trans (map_zero _).symm)

include R in
theorem excludes (fj : h.Free j) (dim : 1 < h.ranks.dim j) (s : Finset I)
    (out : j ∉ s) (fs : ∀ i ∈ s,h.Free i) (ind : h.ranks.independent j s) :
    ¬ Seed.Admits x j s :=
  R.law.excluded (R.one_full fj) (R.split _ fj dim s out fs ind) fj fs out

include R in
theorem sound (c : h.Circuit j s) {A : EndAt D K j} (t : Seed.Transported x j s A) :
    L.Line j A := by
  obtain ⟨i,hi⟩ := c.has_member
  have fs : ∀ i ∈ s,h.Free i := fun _ hu => c.unpaired hu
  have fr : ∀ u ∈ insert j s,h.Free u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | m
    · exact c.free
    exact fs u m
  have get (u : Finset I) (le : u ⊂ s) : R.law.Rigid (insert j u) :=
    R.rigid _ (fun a ha => fr a (Finset.insert_subset_insert j le.1 ha)) (c.full_add le)
  exact R.law.single_of_three hi c.outside c.free fs (R.one_full c.free)
    (R.rigid _ fs (c.full (Finset.Subset.refl _))) (get _ (c.many hi))
    (get _ (Finset.erase_ssubset hi)) t

end Recovery

end Holant.Pauli.Change.Ready
