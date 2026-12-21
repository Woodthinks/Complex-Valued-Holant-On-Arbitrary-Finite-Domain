import Framework.TraceReadout

/-! One list of actual transfers, of size at most the algebra dimension, recovers every commuting trace. The readout does not require the projections themselves in the algebra. -/
set_option autoImplicit false
set_option maxHeartbeats 1060000
noncomputable section
namespace Holant.Framework.Separation
open Matrix Module

variable {D : Type} [Fintype D] [DecidableEq D]
variable (S : Submonoid (Matrix D D ℂ))

def asPoint (x : S) : algebra S := ⟨x.val,Submodule.subset_span x.property⟩

theorem tests :
    ∃ n ≤ finrank ℂ (algebra S), ∃ Y : Fin n → S,
      ∀ P : Matrix D D ℂ, (∀ x ∈ S, Commute P x) →
        ∃ c : Fin n → ℂ, ∀ x ∈ S, trace (P*x)=∑ i, c i * trace ((Y i).val*x) := by
  obtain ⟨n,k,Y,_,l⟩ := sample (asPoint S)
  refine ⟨n,k,Y,fun P p => ?_⟩
  suffices ∃ c : Fin n → ℂ, ∀ x : algebra S,
      traceForm S P x=∑ i, c i * traceForm S (Y i).val x by
    obtain ⟨c,m⟩ := this
    exact ⟨c,fun x hx => m (asPoint S ⟨x,hx⟩)⟩
  refine (readout (fun i => traceForm S (Y i).val) (traceForm S P)).mpr ?_
  intro x h
  apply detects S P p x
  intro y b
  obtain ⟨c,t⟩ := l (asPoint S ⟨y,b⟩) (Submodule.subset_span (Set.mem_range_self _))
  have g (i : Fin n) : traceForm S x.val (asPoint S (Y i))=0 := by
    change trace (x.val * (Y i).val)=0
    rw [trace_mul_comm]; exact h i
  change trace (y*x.val)=0
  rw [trace_mul_comm]
  change traceForm S x.val (asPoint S ⟨y,b⟩)=0
  rw [← t,map_sum]
  simp [g]

theorem limit : finrank ℂ (algebra S) ≤ Fintype.card D ^ 2 := by
  simpa [Module.finrank_matrix,sq] using (algebra S).finrank_le

end Holant.Framework.Separation
