import Holant.MachineScanCoefficient

/-! Specialization needs only one integral transporter for each
matrix unit of the trace projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Field K]
  [DecidableEq X] [DecidableEq Y] {P D : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K} {F : Matrix (X × Y) Z K}



variable {O L : Type} [CommRing O] [Field L] (u : O →+* K)
    (φ : O →+* L) (hi : Function.Injective φ) [Fintype Z]
    {A : Matrix (X × Y) Z O} {B : Matrix Z (X × Y) O}
    {T H : Matrix X X O} {E : Matrix (X × X) (X × X) O}

include hi in
theorem specialize
    (h : Record (A.map φ) (B.map φ) (T.map φ) (H.map φ) (E.map φ))
    (w : ∀ i j, ∃ W : Matrix Y Y O,
      (readPair (E.map φ) (Matrix.single i j 1) ⊗ₖ (1 : Matrix Y Y L)) * A.map φ =
        ((1 : Matrix X X L) ⊗ₖ (W.map φ)) * A.map φ) :
    Record (A.map u) (B.map u) (T.map u) (H.map u) (E.map u) := by
  constructor
  · have c : (firstTrace (A * B) * T).map φ = H.map φ := by
      rw [Matrix.map_mul,firstTrace_map,Matrix.map_mul,h.inverse]
    have r := shifted u φ hi c
    rwa [Matrix.map_mul,firstTrace_map,Matrix.map_mul] at r
  · intro i j k l
    exact congrArg u (hi (h.flip i j k l))
  · intro i j
    let D := read E (Matrix.single i j 1)
    obtain ⟨W,z⟩ := w i j
    have c : (D * H).map φ = D.map φ := by
      simp only [D,Matrix.map_mul,read_map,single_map]
      exact (h.acts i j).1
    have g : ((D ⊗ₖ (1 : Matrix Y Y O)) * A).map φ =
        (((1 : Matrix X X O) ⊗ₖ W) * A).map φ := by
      simp only [D,Matrix.map_mul,pair_map,read_map,single_map,
        Matrix.map_one _ (map_zero _) (map_one _)]
      exact z
    have p := shifted u φ hi c
    have q := shifted u φ hi g
    simp only [D,Matrix.map_mul,pair_map,read_map,single_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at p q
    exact ⟨p,W.map u,q⟩
  · intro i j
    let R := sample (A * B) T (Matrix.single i j 1)
    have c : (read E R).map φ = R.map φ := by
      simp only [R,read_map,sample_map,Matrix.map_mul,single_map,h.fixed]
    have p := shifted u φ hi c
    simpa only [R,read_map,sample_map,Matrix.map_mul,single_map] using p

end Holant.Oracle.Chart.Transfer
