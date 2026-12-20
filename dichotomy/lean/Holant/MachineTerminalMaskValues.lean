import Holant.MachineTerminalMaskFrame

/-! The canonical mask frame reads the original physical table at the
chosen mask coordinates, on both orientations of a wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Controlled Oracle.Chart.Weyl
open scoped Classical

variable {D C W K : Type} [Fintype D] [DecidableEq D] [Fintype C] [Fintype W] [Field K]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool) (mask : C → D → Prop)

def maskInclusion (c : C) : Matrix D {a : D // mask c a} K :=
  Controlled.inc K (Function.Embedding.subtype (mask c))

def maskRestriction (c : C) : Matrix {a : D // mask c a} D K := (maskInclusion mask c)ᵀ

omit [Fintype D] [Fintype C] [Fintype W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] in
theorem incidenceWrite_mask (v : W) (i : I v)
    (a : {x : D // mask (edge pin v i) x}) (b : D) :
    incidenceWrite pin (maskInclusion (K := K) mask) (maskRestriction (K := K) mask) v i a b =
      if b = a.val then 1 else 0 := by
  unfold incidenceWrite maskInclusion maskRestriction Controlled.inc
  cases dual pin v i <;> rfl

omit [Fintype C] [Fintype W] in
/-- No numerical coordinate search is involved in the canonical
mask frame: it selects the original entry exactly. -/
theorem compressActive_mask (f : Input K D I) (v : W)
    (z : ∀ i : I v,{x : D // mask (edge pin v i) x}) :
    compressActive pin (maskInclusion (K := K) mask) (maskRestriction (K := K) mask) f v z =
      f v (fun i => (z i).val) := by
  unfold compressActive Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (fun i => (z i).val)]
  · simp [Oracle.Chart.Weyl.kron,incidenceWrite_mask]
  · intro t ht different
    obtain ⟨i,hi⟩ := Function.ne_iff.mp different
    have zero : (Oracle.Chart.Weyl.kron
        (incidenceWrite pin (maskInclusion (K := K) mask)
          (maskRestriction (K := K) mask) v)) z t = 0 := by
      unfold Oracle.Chart.Weyl.kron
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [incidenceWrite_mask,hi]
    exact mul_eq_zero_of_left zero _
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

/-- Local visits choose each incidence separately, including both ends
of a self-loop. -/
def incidenceMaskCompress (v : W) (m : I v → D → Prop) (f : (I v → D) → K) :
    (∀ i : I v,{x : D // m i x}) → K :=
  Oracle.Chart.Weyl.kron (fun i => (Controlled.inc K (Function.Embedding.subtype (m i)))ᵀ) *ᵥ f

omit [Fintype W] in
theorem incidenceMaskCompress_apply (v : W) (m : I v → D → Prop)
    (f : (I v → D) → K) (z : ∀ i : I v,{x : D // m i x}) :
    incidenceMaskCompress (K := K) v m f z = f (fun i => (z i).val) := by
  unfold incidenceMaskCompress Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (fun i => (z i).val)]
  · simp [Oracle.Chart.Weyl.kron,Controlled.inc]
  · intro t ht different
    obtain ⟨i,hi⟩ := Function.ne_iff.mp different
    have zero : (Oracle.Chart.Weyl.kron
        (fun i => (Controlled.inc K (Function.Embedding.subtype (m i)))ᵀ)) z t = 0 := by
      unfold Oracle.Chart.Weyl.kron
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Controlled.inc,hi]
    exact mul_eq_zero_of_left zero _
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

end Holant.Channel.Filtration.Physical
