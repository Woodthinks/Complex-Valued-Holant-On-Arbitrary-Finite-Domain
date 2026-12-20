import Holant.MachineTerminalPortGauge

/-! Combine independent head/sector changes at all incidences into
one product gauge on the complete local slot word. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {J : I → Type} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
  {A : ∀ i,J i → Type} [∀ i j,Fintype (A i j)]

def groupPortWord : (∀ p : Σ i,J i,A p.1 p.2) ≃ ∀ i,∀ j,A i j where
  toFun x i j := x ⟨i,j⟩
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [(i : I) → DecidableEq (J i)] [(i : I) → (j : J i) → Fintype (A i j)] in
/-- The product over physical incidences and the product over all
local slots are the same coefficient matrix. -/
theorem grouped_port_kron (c : I → K) (X : ∀ i j,Matrix (A i j) (A i j) K) :
    (kron (fun i => c i • kron (X i))).submatrix
        (groupPortWord (A:=A)) (groupPortWord (A:=A)) =
      (∏ i,c i) • kron (fun p : Σ i,J i => X p.1 p.2) := by
  ext a b
  simp only [Matrix.submatrix_apply,kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Fintype.prod_sigma,groupPortWord,Equiv.coe_fn_mk]

/-- Reindexing the input and output by the same product-word equivalence
commutes with the local tensor contraction. -/
theorem grouped_port_mulVec (c : I → K) (X : ∀ i j,Matrix (A i j) (A i j) K)
    (f : (∀ i,∀ j,A i j) → K) :
    (fun z => (kron (fun i => c i • kron (X i)) *ᵥ f) (groupPortWord (A:=A) z)) =
      (∏ i,c i) • (kron (fun p : Σ i,J i => X p.1 p.2) *ᵥ
        (fun z => f (groupPortWord (A:=A) z))) := by
  funext z
  unfold Matrix.mulVec dotProduct
  rw [← (groupPortWord (A:=A)).sum_comp]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have h := congrFun (congrFun (grouped_port_kron (A:=A) c X) z) t
  simpa only [Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc] using congrArg (· * f (groupPortWord (A:=A) t)) h

variable {D : Type} [Fintype D] [DecidableEq D]
  {B : I → Type} [∀ i,Fintype (B i)]
  (side : I → Bool) (g : I → (Matrix D D K)ˣ)
  (U : ∀ i,Matrix D (∀ j,A i j) K) (V : ∀ i,Matrix (∀ j,A i j) D K)
  (Y : ∀ i,Matrix D (B i) K) (Z : ∀ i,Matrix (B i) D K)
  (P : I → Matrix D D K)

/-- A different sector and a different product gauge may be used at
each incidence, including both ends of the same loop. -/
theorem portCompress_slotGauge
    (uv : ∀ i,U i * V i = P i) (vu : ∀ i,V i * U i = 1)
    (yz : ∀ i,Y i * Z i = (g i).val * P i * (g i).inv)
    (zy : ∀ i,Z i * Y i = 1)
    (coords : ∀ i,B i ≃ ∀ j,A i j)
    (c : I → K) (X : ∀ i j,Matrix (A i j) (A i j) K)
    (entry : ∀ i,(portChange side (fun i => (g i).val * U i)
        (fun i => V i * (g i).inv) Y Z i).submatrix (coords i).symm id = c i • kron (X i))
    (scale : K) (f : (I → D) → K) :
    let word : (∀ p : Σ i,J i,A p.1 p.2) → ∀ i,B i :=
      fun z i => (coords i).symm (groupPortWord (A:=A) z i)
    (fun z => portCompress side Y Z (scale • (kron (portGauge (D := D) side g) *ᵥ f)) (word z)) =
      (scale * ∏ i,c i) • (kron (fun p : Σ i,J i => X p.1 p.2) *ᵥ
        (fun z => portCompress side U V f (groupPortWord (A:=A) z))) := by
  let C := portChange side (fun i => (g i).val * U i) (fun i => V i * (g i).inv) Y Z
  let word : (∀ p : Σ i,J i,A p.1 p.2) → ∀ i,B i :=
    fun z i => (coords i).symm (groupPortWord (A:=A) z i)
  have change := portCompress_change_scaled side g U V Y Z P uv (fun i => by
    rw [vu i]
    apply Matrix.ext
    intro x y
    by_cases h : x = y <;> simp [Matrix.one_apply,h]) yz zy scale f
  funext z
  have atWord := congrFun change (word z)
  rw [atWord]
  change scale * ((kron C *ᵥ portCompress side U V f) (word z)) = _
  have regroup : (kron C *ᵥ portCompress side U V f) (word z) =
      (kron (fun i => c i • kron (X i)) *ᵥ portCompress side U V f)
        (groupPortWord (A:=A) z) := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    unfold kron
    apply Finset.prod_congr rfl
    intro i hi
    have h := congrFun (congrFun (entry i) (groupPortWord (A:=A) z i)) (t i)
    simpa [C,word,Matrix.submatrix_apply,kron] using h
  rw [regroup]
  have grouped := congrFun (grouped_port_mulVec (A:=A) c X (portCompress side U V f)) z
  simp only [Pi.smul_apply,smul_eq_mul] at grouped ⊢
  rw [grouped]
  ring

end Holant.Channel.Filtration.Physical
