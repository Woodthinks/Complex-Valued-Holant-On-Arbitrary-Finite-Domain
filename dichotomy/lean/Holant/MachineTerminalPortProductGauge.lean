import Holant.MachineTerminalPortSlotGauge

/-! Assemble the reciprocal slot gauges of every physical incidence
into one invertible product gauge for the full local row. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Field K]
  {J : I → Type} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
  {A : ∀ i,J i → Type} [∀ i j,Fintype (A i j)]
  (side : I → Bool) (g : I → (Matrix D D K)ˣ)
  (U : ∀ i,Matrix D (∀ j,A i j) K) (V : ∀ i,Matrix (∀ j,A i j) D K)
  (Y : ∀ i,Matrix D (∀ j,A i j) K) (Z : ∀ i,Matrix (∀ j,A i j) D K)
  (P : I → Matrix D D K)

/-- Each local label chooses its own pair of reciprocal frames; no
wire-wide choice is required at a self-loop. -/
theorem portCompress_product_gauge
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = (g i).val * P i * (g i).inv)
    (zy : ∀ i,Z i * Y i = 1)
    (c : I → K) (live : ∀ i,c i ≠ 0)
    (X T : ∀ i j,Matrix (A i j) (A i j) K)
    (xt : ∀ i j,X i j * T i j = 1) (tx : ∀ i j,T i j * X i j = 1)
    (forward : ∀ i,Z i * ((g i).val * U i) = c i • kron (X i))
    (backward : ∀ i,(V i * (g i).inv) * Y i = (c i)⁻¹ • kron (T i))
    (scale : K) (scaleLive : scale ≠ 0) (f : (I → D) → K) :
    ∃ (u : K) (H H' : ∀ p : Σ i,J i,Matrix (A p.1 p.2) (A p.1 p.2) K),
      u ≠ 0 ∧ (∀ p,H p * H' p = 1) ∧ (∀ p,H' p * H p = 1) ∧
      (fun z => portCompress side Y Z (scale • (kron (portGauge side g) *ᵥ f))
        (groupPortWord (A:=A) z)) =
        u • (kron H *ᵥ (fun z => portCompress side U V f (groupPortWord (A:=A) z))) ∧
      (∀ i j,H ⟨i,j⟩ = if side i then (T i j)ᵀ else X i j) ∧
      (∀ i j,H' ⟨i,j⟩ = if side i then (X i j)ᵀ else T i j) := by
  let q (i : I) : K := if side i then (c i)⁻¹ else c i
  let H (p : Σ i,J i) : Matrix (A p.1 p.2) (A p.1 p.2) K :=
    if side p.1 then (T p.1 p.2)ᵀ else X p.1 p.2
  let H' (p : Σ i,J i) : Matrix (A p.1 p.2) (A p.1 p.2) K :=
    if side p.1 then (X p.1 p.2)ᵀ else T p.1 p.2
  have entry (i : I) : portChange side (fun i => (g i).val * U i)
      (fun i => V i * (g i).inv) Y Z i = q i • kron (fun j => H ⟨i,j⟩) := by
    by_cases h : side i
    · simp only [portChange,q,H,h,ite_true,backward,Matrix.transpose_smul]
      congr 1
    · simp [portChange,q,H,h,forward]
  have qLive (i : I) : q i ≠ 0 := by
    by_cases h : side i <;> simp [q,h,live i]
  have tensor := portCompress_slotGauge side g U V Y Z P uv vu yz (fun i => by
    rw [zy i]
    apply Matrix.ext
    intro x y
    by_cases h : x = y <;> simp [Matrix.one_apply,h])
    (fun _ => Equiv.refl _) q (fun i j => H ⟨i,j⟩)
    (fun i => by simpa using entry i) scale f
  refine ⟨scale * ∏ i,q i,H,H',mul_ne_zero scaleLive
    (Finset.prod_ne_zero_iff.mpr fun i _ => qLive i),?_,?_,?_⟩
  · intro ⟨i,j⟩
    by_cases h : side i
    · simp only [H,H',h,ite_true,← Matrix.transpose_mul,xt,Matrix.transpose_one]
    · simp [H,H',h,xt]
  · intro ⟨i,j⟩
    by_cases h : side i
    · simp only [H,H',h,ite_true,← Matrix.transpose_mul,tx,Matrix.transpose_one]
    · simp [H,H',h,tx]
  · exact ⟨by simpa using tensor,fun _ _ => rfl,fun _ _ => rfl⟩

end Holant.Channel.Filtration.Physical
