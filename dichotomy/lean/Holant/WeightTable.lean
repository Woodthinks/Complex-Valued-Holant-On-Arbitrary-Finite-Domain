import Holant.WeightDeletion
import Holant.ChannelFlagRegular

/-! The surviving optimal flow in the format required by the flag argument. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}

namespace Pattern
open Channel.Filtration.Physical

variable [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)] [∀ v, Fintype (A v)]
    (P : Pattern C D I A) (m : (Σ v,A v) → ℝ)

def tuple (v : W) (x : A v) (i : I v) := P.label v i x

def table (v : W) := marginal (P.tuple v) (localize v m)

variable [∀ v, DecidableEq (I v)]

omit [Fintype W] [Fintype C] in
theorem table_total (v : W) : ∑ t, P.table m v t = volume m v :=
  Weight.total _ _

omit [Fintype C] in
theorem table_value (z : C → D → ℝ) :
    (∑ v, ∑ t, P.table m v t * degree P.pin z v t) = m ⬝ᵥ P.delta z := by
  rw [dotProduct,Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  exact (push (P.tuple v) (localize v m) (degree P.pin z v)).symm

variable {K : Type} [Field K] {P m}

def Flow.matched (h : P.Flow m) (p : C → D → D) (g : Input K D I)
    (hs : ∀ v t, Supported P.pin p g v t ↔
      ∃ x, P.tuple v x = t ∧ 0 < m ⟨v,x⟩) : MatchedFlow P.pin p g where
  mass := P.table m
  nonneg v := marginal_nonneg _ _ (fun y => h.nonneg ⟨v,y⟩)
  positive v t := (marginal_positive _ (p := localize v m)
    (fun y => h.nonneg ⟨v,y⟩) t).trans (hs v t).symm
  total v := (P.table_total m v).trans (h.total v)
  balance z := by
    rw [P.table_value,P.delta_value]
    simp [h.equal]

variable {L : C → Submodule ℚ (D → ℚ)} {s : (Σ v,A v) → ℚ}
    (H : P.Selection L s)

def Selection.matched (p : C → D → D) (g : Input K D I)
    (hs : ∀ v t, Supported P.pin p g v t ↔
        (∃ x, P.tuple v x = t) ∧ ∀ i, P.survives H.m (P.pin ⟨v,i⟩).1 (t i)) :
    MatchedFlow P.pin p g := by
  apply H.flow.matched
  intro v t
  rw [hs]
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,rfl,(H.edgewise v x).mpr hx⟩
  rintro ⟨x,rfl,hx⟩
  exact ⟨⟨x,rfl⟩,(H.edgewise v x).mp hx⟩

end Pattern
end Holant.Weight
