import Holant.MachineFibreReadRelay

/-! Turning along a wire in common physical coordinates exchanges the row
and column coordinates. Thus one integral packet certifies the projections
at both ends under the paired gauge. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Relay
open Matrix Weyl

variable {X k O K Ω : Type} [CommRing k] [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem turn_identity :
    turn (1 : Matrix X X k) 1 = (1 : Matrix (X × X) (X × X) k).submatrix (Equiv.prodComm X X) id := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [turn,Matrix.of_apply,Matrix.submatrix_apply,Matrix.one_apply,Equiv.prodComm_apply,
    Prod.swap_prod_mk,Prod.mk.injEq,id_eq]
  by_cases e : b = x
  · subst b
    simp
  · simp [e,Ne.symm e]

theorem pass_identity (M : Label X k) :
    pass (1 : Matrix X X k) 1 M = M.submatrix Prod.swap Prod.swap := by
  let s := Equiv.prodComm X X
  have opp : (1 : Matrix (X × X) (X × X) k).submatrix s id =
      (1 : Matrix (X × X) (X × X) k).submatrix id s := by
    ext ⟨x,y⟩ ⟨a,b⟩
    simp only [s,Matrix.submatrix_apply,Matrix.one_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
      Prod.mk.injEq,id_eq,and_comm]
  calc
    pass (1 : Matrix X X k) 1 M =
        ((1 : Matrix (X × X) (X × X) k).submatrix s id * M) *
          (1 : Matrix (X × X) (X × X) k).submatrix id s := by
      simp only [pass,Matrix.transpose_one,turn_identity]
      rw [← opp]
    _ = M.submatrix Prod.swap Prod.swap := by
      change ((1 : Matrix (X × X) (X × X) k).submatrix s (Equiv.refl _) * M) *
        (1 : Matrix (X × X) (X × X) k).submatrix (Equiv.refl _) s = _
      rw [Matrix.one_submatrix_mul s (Equiv.refl _)]
      change M.submatrix s id * (1 : Matrix (X × X) (X × X) k).submatrix (Equiv.refl _) s = _
      rw [Matrix.mul_submatrix_one (Equiv.refl _) s,Matrix.submatrix_submatrix]
      rfl

variable [CommRing O] [Field K] [Field Ω]

omit [CommRing k] [Fintype X] [DecidableEq X] in
theorem Source.opposite {u : O →+* ℂ} {ρ : O →+* Ω} {θ : K →+* Ω}
    {A : Label X ℂ} {M : Label X K} (h : Source u ρ θ A M) :
    Source u ρ θ (A.submatrix Prod.swap Prod.swap) (M.submatrix Prod.swap Prod.swap) := by
  obtain ⟨L,hL,hM⟩ := h
  exact ⟨L.submatrix Prod.swap Prod.swap,
    congrArg (fun M : Label X ℂ => M.submatrix Prod.swap Prod.swap) hL,
    congrArg (fun M : Label X Ω => M.submatrix Prod.swap Prod.swap) hM⟩

end Holant.Oracle.Chart.Relay

namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Relay
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [AddCommGroup I]
  (T : Projective X I) {U V : Op X}

/-- The canonical opposite Pauli packet is exactly the wire-flip of the
first packet after the inverse-transpose gauge change. -/
theorem changed_opposite (uv : U * V = 1) (vu : V * U = 1) (i : I) :
    T.transposed.changed Vᵀ Uᵀ i = (T.changed U V i).submatrix Prod.swap Prod.swap := by
  have h := Relay.pass_changed (S := Vᵀ) (T := Uᵀ) vu (1 : Op X) 1 (T.lineProjector i)
  rw [Matrix.mul_one,Matrix.transpose_transpose,uv,Matrix.mul_one,Matrix.transpose_transpose,uv] at h
  have hT := T.partner_projection (1 : Op X) (by simp) (by simp) i
  have flip : T.transposed.lineProjector i = Relay.pass 1 1 (T.lineProjector i) :=
    hT.trans (by rw [Matrix.conjTranspose_one])
  rw [changed,flip]
  rw [← h,Relay.pass_identity]
  rfl

variable {O K Ω : Type} [CommRing O] [Field K] [Field Ω]

theorem source_opposite (uv : U * V = 1) (vu : V * U = 1)
    {u : O →+* ℂ} {ρ : O →+* Ω} {θ : K →+* Ω} {Q : I → Label X K}
    (lift : ∀ i, Relay.Source u ρ θ (T.changed U V i) (Q i)) :
    ∀ i, Relay.Source u ρ θ (T.transposed.changed Vᵀ Uᵀ i) (Weyl.opposite Q i) := by
  intro i
  rw [T.changed_opposite uv vu i]
  exact (lift i).opposite

end Holant.Pauli.Projective
