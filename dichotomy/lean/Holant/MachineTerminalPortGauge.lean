import Holant.MachineTerminalGaugeNonzero
import Holant.MachineTerminalMaskValues

/-! Independent sector choices at the incidences of a single vertex
admit the same reciprocal coordinate change, including self-loops. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A B : I → Type} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
  (side : I → Bool)

def portWrite (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (i : I) : Matrix (A i) D K := if side i then (U i)ᵀ else V i

def portCompress (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (f : (I → D) → K) : (∀ i,A i) → K := kron (portWrite side U V) *ᵥ f

def portChange (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K) (i : I) :
    Matrix (B i) (A i) K := if side i then (V i * Y i)ᵀ else Z i * U i

theorem portCompress_change (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K)
    (P : I → Matrix D D K)
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = P i) (zy : ∀ i,Z i * Y i = 1)
    (f : (I → D) → K) :
    portCompress side Y Z f = kron (portChange side U V Y Z) *ᵥ portCompress side U V f := by
  have entry (i : I) : portWrite side Y Z i =
      portChange side U V Y Z i * portWrite side U V i := by
    have compared := paired_frame_compare (uv i) (vu i) (yz i) (zy i)
    unfold portWrite portChange
    by_cases h : side i = true
    · simp only [ite_eq_left h]
      rw [← Matrix.transpose_mul,compared.2.2.1]
    · simp only [ite_eq_right h]
      exact compared.2.2.2.symm
  unfold portCompress
  rw [Matrix.mulVec_mulVec,kron_mul,← funext entry]

omit [Fintype I] [DecidableEq I] in
theorem portChange_inverse (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K)
    (P : I → Matrix D D K)
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = P i) (zy : ∀ i,Z i * Y i = 1) (i : I) :
    portChange side Y Z U V i * portChange side U V Y Z i = 1 := by
  have pair := paired_frame_compare (uv i) (vu i) (yz i) (zy i)
  unfold portChange
  by_cases h : side i = true
  · simp only [ite_eq_left h]
    rw [← Matrix.transpose_mul,pair.1,Matrix.transpose_one]
  · simp only [ite_eq_right h]
    exact pair.1

theorem portCompress_change_nonzero (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K)
    (P : I → Matrix D D K)
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = P i) (zy : ∀ i,Z i * Y i = 1)
    (f : (I → D) → K) : portCompress side Y Z f ≠ 0 ↔ portCompress side U V f ≠ 0 := by
  rw [portCompress_change side U V Y Z P uv vu yz zy]
  exact kron_mulVec_ne_zero_iff (portChange side U V Y Z) (portChange side Y Z U V)
    (portChange_inverse side U V Y Z P uv vu yz zy) (portCompress side U V f)

variable [DecidableEq D]

def portGauge (g : I → (Matrix D D K)ˣ) (i : I) : Matrix D D K :=
  if side i then (g i).invᵀ else (g i).val

omit [(i : I) → Fintype (A i)] in
theorem portCompress_pairedGauge (g : I → (Matrix D D K)ˣ)
    (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (f : (I → D) → K) :
    portCompress side (fun i => (g i).val * U i) (fun i => V i * (g i).inv)
      (kron (portGauge side g) *ᵥ f) = portCompress side U V f := by
  unfold portCompress
  rw [Matrix.mulVec_mulVec,kron_mul]
  congr 2
  funext i
  unfold portWrite portGauge
  by_cases h : side i = true
  · simp only [ite_eq_left h,Matrix.transpose_mul]
    rw [Matrix.mul_assoc,← Matrix.transpose_mul,(g i).inv_val,Matrix.transpose_one,Matrix.mul_one]
  · simp only [ite_eq_right h]
    rw [Matrix.mul_assoc,(g i).inv_val,Matrix.mul_one]

/-- The per-incidence gauge comparison does not identify the two
sector labels on the opposite ends of a loop. -/
theorem portCompress_change_scaled (g : I → (Matrix D D K)ˣ)
    (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K)
    (P : I → Matrix D D K)
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = (g i).val * P i * (g i).inv)
    (zy : ∀ i,Z i * Y i = 1) (c : K) (f : (I → D) → K) :
    portCompress side Y Z (c • (kron (portGauge side g) *ᵥ f)) =
      c • (kron (portChange side (fun i => (g i).val * U i)
        (fun i => V i * (g i).inv) Y Z) *ᵥ portCompress side U V f) := by
  unfold portCompress at *
  rw [Matrix.mulVec_smul]
  change c • portCompress side Y Z (kron (portGauge side g) *ᵥ f) = _
  rw [portCompress_change side (fun i => (g i).val * U i)
    (fun i => V i * (g i).inv) Y Z (fun i => (g i).val * P i * (g i).inv)
    (fun i => (gauge_frame (g i).val (g i).inv (g i).inv_val (U i) (V i) (uv i) (vu i)).1)
    (fun i => (gauge_frame (g i).val (g i).inv (g i).inv_val (U i) (V i) (uv i) (vu i)).2)
    yz zy,portCompress_pairedGauge]
  rfl

theorem portCompress_change_scaled_nonzero (g : I → (Matrix D D K)ˣ)
    (U : ∀ i,Matrix D (A i) K) (V : ∀ i,Matrix (A i) D K)
    (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K)
    (P : I → Matrix D D K)
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = (g i).val * P i * (g i).inv)
    (zy : ∀ i,Z i * Y i = 1) (c : K) (hc : c ≠ 0) (f : (I → D) → K) :
    portCompress side Y Z (c • (kron (portGauge side g) *ᵥ f)) ≠ 0 ↔
      portCompress side U V f ≠ 0 := by
  rw [portCompress_change_scaled side g U V Y Z P uv vu yz zy]
  exact scaled_kron_mulVec_ne_zero_iff
    (portChange side (fun i => (g i).val * U i) (fun i => V i * (g i).inv) Y Z)
    (portChange side Y Z (fun i => (g i).val * U i) (fun i => V i * (g i).inv))
    (portChange_inverse side (fun i => (g i).val * U i) (fun i => V i * (g i).inv) Y Z
      (fun i => (g i).val * P i * (g i).inv)
      (fun i => (gauge_frame (g i).val (g i).inv (g i).inv_val (U i) (V i) (uv i) (vu i)).1)
      (fun i => (gauge_frame (g i).val (g i).inv (g i).inv_val (U i) (V i) (uv i) (vu i)).2)
      yz zy) c hc (portCompress side U V f)

end Holant.Channel.Filtration.Physical
