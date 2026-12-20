import Holant.ScalarCoverProbeLift
import Holant.MachineScanGridView

/-! Tensoring the independently lifted incidences. The inverse scales
on the adjoints keep the global operator nonsingular on its sector. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Oracle.Chart.Transfer JointFrame Quadratic Descent Channel Channel.Filtration Pauli
open scoped Classical

variable {I K L D : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [Fintype D] [DecidableEq D] {ν : Place L} {φ : K →+* L}

omit [DecidableEq I] [Fintype D] [DecidableEq D] in
private theorem kron_lifts (U : I → Matrix D D ν.A)
    {k : Type} [Field k] (σ : ν.A →+* k)
    (M : I → Matrix D D k) (c : I → k)
    (eq : ∀ i,(U i).map σ = c i • M i) :
    (Matrix.of (fun x y : I → D => ∏ i,U i (x i) (y i))).map σ = (∏ i,c i) • kron M := by
  ext x y
  change σ (∏ i,U i (x i) (y i)) = (∏ i,c i) * ∏ i,M i (x i) (y i)
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun P : Matrix D D k => P (x i) (y i)) (eq i)

theorem ProbeLift.vertex (a : I → ChartFrame D D L)
    (A : I → Channel.Op D) (X : I → Matrix D D K)
    (unitary : ∀ i,(a i).source.g.inv = (a i).source.g.valᴴ)
    (lifts : ∀ i,ProbeLift ν φ (a i) (A i) (X i)) :
    let U := kron (fun i => (a i).source.g.val)
    let V := BasisMap.product (fun i => (a i).numeric)
    ∃ S T : Matrix (I → D) (I → D) ν.A, ∃ s : ℂˣ, ∃ t : Lˣ,
      S.map ν.A.subtype = s.val • (U * kron A * Uᴴ) ∧
      T.map ν.A.subtype = s.inv • (U * (kron A)ᴴ * Uᴴ) ∧
      (kron X).map φ = t.val • V.push (S.map ν.reduce) := by
  choose S T c r h g m using lifts
  let N (U : I → Matrix D D ν.A) := Matrix.of (fun x y : I → D => ∏ i,U i (x i) (y i))
  have star (Z : I → Matrix D D ℂ) : (kron Z)ᴴ = kron (fun i => (Z i)ᴴ) := by
    ext i j
    simp only [kron,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  let total {F : Type} [Field F] (a : I → Fˣ) : Fˣ :=
    ⟨∏ i,(a i).val,∏ i,(a i).inv,
      by rw [← Finset.prod_mul_distrib]; simp only [Units.val_inv,Finset.prod_const_one],
      by rw [← Finset.prod_mul_distrib]; simp only [Units.inv_val,Finset.prod_const_one]⟩
  refine ⟨N S,N T,total c,total r,?_,?_,?_⟩
  · rw [star,kron_mul,kron_mul]
    have eq := kron_lifts S ν.A.subtype (fun i => Controlled.conj (a i).source.g (A i))
      (fun i => (c i).val) h
    simpa only [Controlled.conj,unitary,N,total] using eq
  · rw [star,star,kron_mul,kron_mul]
    have eq := kron_lifts T ν.A.subtype (fun i => Controlled.conj (a i).source.g (A i)ᴴ)
      (fun i => (c i).inv) g
    simpa only [Controlled.conj,unitary,N,total] using eq
  · have low : (N S).map ν.reduce = kron (fun i => (S i).map ν.reduce) := by
      ext x y
      simp only [N,Matrix.map_apply,Matrix.of_apply,kron,map_prod]
    rw [low]
    change (kron X).map φ = (∏ i,(r i).val) •
      (kron (fun i => (a i).numeric.u) * _ * kron (fun i => (a i).numeric.v))
    rw [kron_mul,kron_mul]
    ext x y
    change φ (∏ i,X i (x i) (y i)) =
      (∏ i,(r i).val) * ∏ i,(a i).numeric.push ((S i).map ν.reduce) (x i) (y i)
    rw [map_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      congrArg (fun P : Matrix D D L => P (x i) (y i)) (m i)

end Holant.Oracle.Chart.Weyl
