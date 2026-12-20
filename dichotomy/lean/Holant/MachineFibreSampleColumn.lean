import Holant.MachineTerminalFibreValidity

/-! A nonzero two-letter slice determines its actual terminal factor, including the
searched change of basis. The untouched register and pairs retain the same values. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Channel.Filtration.Rigid
open scoped Classical

variable {K Ω X Y : Type} [Field K] [Field Ω] [Algebra K Ω]
    {B : Fibre K} {v : Fin B.reg.v} {i : Fin (B.m v)}

def ColumnSample (B : Fibre K) (v : Fin B.reg.v) (i : Fin (B.m v))
    (M : Matrix X Y K) (l : X → B.A v i) (r : Y → B.H v i) : Prop :=
  ∃ k : X → Y → B.Key v,
    (∀ a b,Pieces.head (B.data v) (k a b) = M a b) ∧
    (∀ a b,(k a b).2.1 i = l a) ∧ (∀ a b,(k a b).2.2 i = r b) ∧
    ∀ a b u w,(k a b).1 = (k u w).1 ∧
      ∀ j,j ≠ i → (k a b).2.1 j = (k u w).2.1 j ∧ (k a b).2.2 j = (k u w).2.2 j

theorem ColumnSample.projective (C : TerminalComparison B Ω v)
    {M : Matrix X Y K} {l : X → B.A v i} {r : Y → B.H v i}
    (sample : B.ColumnSample v i M l r) (live : M ≠ 0) :
    ∃ c : Ω,c ≠ 0 ∧ ∀ a b,C.localFactor.pure i (r b) (l a) = c * algebraMap K Ω (M a b) := by
  obtain ⟨k,read,left,right,rest⟩ := sample
  obtain ⟨u,w,h⟩ : ∃ u w,M u w ≠ 0 := by
    by_contra! all
    exact live (Matrix.ext all)
  have hz : Pieces.head (B.data v) (k u w) ≠ 0 := (read u w).trans_ne h
  obtain ⟨c,hc,hc'⟩ := C.pure_slice (k u w) hz i
  change (Pieces.arc (B.data v) (k u w) i).map (algebraMap K Ω) =
    c • C.localFactor.pure i at hc'
  let d := (algebraMap K Ω) (Pieces.head (B.data v) (k u w))⁻¹
  have hd : d ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero hz)
  refine ⟨c⁻¹ * d,mul_ne_zero (inv_ne_zero hc) hd,?_⟩
  intro a b
  obtain ⟨reg,fixed⟩ := rest a b u w
  have L : Function.update (k u w).2.1 i (l a) = (k a b).2.1 := by
    funext j
    by_cases e : j = i
    · subst j
      rw [Function.update_self,left]
    · rw [Function.update_of_ne e,(fixed j e).1]
  have R : Function.update (k u w).2.2 i (r b) = (k a b).2.2 := by
    funext j
    by_cases e : j = i
    · subst j
      rw [Function.update_self,right]
    · rw [Function.update_of_ne e,(fixed j e).2]
  have atPair := congrArg (fun Q => Q (r b) (l a)) hc'
  simp only [Matrix.map_apply,Pieces.arc,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    L,R,← reg,map_mul] at atPair
  have eq : d * algebraMap K Ω (M a b) = c * C.localFactor.pure i (r b) (l a) := by
    rw [← read a b]
    exact atPair
  rw [mul_assoc,eq,inv_mul_cancel_left₀ hc]

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
