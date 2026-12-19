import Holant.MachineScanToralGates

/-! The toral directions preserve each intermediate sector and have
diagonal restrictions on the active columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V] {I : V → Type}
  [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral) {p : Σ v,I v}

theorem magnitudePivot_sector (H : Pauli.Physical S) (W : N.Profile p)
    (z : r.AxisAngle p) (j : W.J) :
    Commute (r.magnitudePivot p z) (W.E j) := by
  let Q := r.magnitudePivot p z
  have adj : Qᴴ = Q := by
    change (r.magnitudePivot p z)ᴴ = r.magnitudePivot p z
    rw [magnitudePivot,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      (Slot.Toral.tilt_pos (N.rotated r.Q p) z.val).isHermitian.eq]
    change 1 - (N.maps p.1 p.2 * (N.maps p.1 p.2)ᴴ)ᴴ + _ = 1 - N.active p + _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rfl
  obtain ⟨c,A,hc,hA,left⟩ := r.products W j H z.val z.property
  have l : Q * W.L.V j = W.L.V j * (c • Change.kron A) := by
    have held : N.active p * W.L.V j = W.L.V j := by
      rw [← r.rotated_support]
      exact r.occupied W j
    change r.magnitudePivot p z * W.L.V j = _
    rw [magnitudePivot,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,held,sub_self,zero_add,left]
  have star_c : star c = c := by
    obtain ⟨_,imag⟩ := Complex.pos_iff.mp hc
    apply Complex.ext
    · simp
    · simp [← imag]
  have right : (W.L.V j)ᴴ * Q = (c • Change.kron A) * (W.L.V j)ᴴ := by
    have h := congrArg Matrix.conjTranspose l
    have adjA : (fun i => (A i)ᴴ) = A := funext fun i => (hA i).isHermitian.eq
    simpa only [Matrix.conjTranspose_mul,adj,Matrix.conjTranspose_smul,star_c,
      Change.kron_star,adjA] using h
  show Q * W.E j = W.E j * Q
  rw [← W.L.supp,← Matrix.mul_assoc Q,l,Matrix.mul_assoc,Matrix.mul_assoc,right]

theorem magnitudePivot_left (z : r.AxisAngle p) :
    r.magnitudePivot p z * N.rotated r.Q p =
      N.rotated r.Q p * Matrix.diagonal (fun i => (Real.exp (z.val i) : ℂ)) := by
  have h : N.active p * N.rotated r.Q p = N.rotated r.Q p := by
    rw [← r.rotated_support,Matrix.mul_assoc,N.rotated_iso,Matrix.mul_one]
  rw [magnitudePivot,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,h,sub_self,zero_add]
  change (N.rotated r.Q p * Matrix.diagonal (fun i => (Real.exp (z.val i) : ℂ)) *
    (N.rotated r.Q p)ᴴ) * N.rotated r.Q p = _
  rw [Matrix.mul_assoc _ _ (N.rotated r.Q p),N.rotated_iso,Matrix.mul_one]

theorem magnitudePivot_adj (z : r.AxisAngle p) :
    (r.magnitudePivot p z)ᴴ = r.magnitudePivot p z := by
  rw [magnitudePivot,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    (Slot.Toral.tilt_pos (N.rotated r.Q p) z.val).isHermitian.eq]
  change 1 - (N.maps p.1 p.2 * (N.maps p.1 p.2)ᴴ)ᴴ + _ = 1 - N.active p + _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rfl

theorem magnitudePivot_right (z : r.AxisAngle p) :
    (N.rotated r.Q p)ᴴ * r.magnitudePivot p z =
      Matrix.diagonal (fun i => (Real.exp (z.val i) : ℂ)) * (N.rotated r.Q p)ᴴ := by
  have h := congrArg Matrix.conjTranspose (r.magnitudePivot_left z)
  simpa only [Matrix.conjTranspose_mul,r.magnitudePivot_adj,
    Matrix.diagonal_conjTranspose,Pi.star_def,Complex.star_def,Complex.conj_ofReal] using h

theorem pivot_left (z : r.AxisAngle p) :
    r.pivot p z * N.rotated r.Q p =
      N.rotated r.Q p * Matrix.diagonal (angleUnit ∘ z.val) :=
  Channel.Saturation.rotate_columns _ _ (N.rotated_iso _ _)

theorem pivot_right (z : r.AxisAngle p) :
    (N.rotated r.Q p)ᴴ * r.pivot p z =
      Matrix.diagonal (angleUnit ∘ z.val) * (N.rotated r.Q p)ᴴ := by
  have h := congrArg Matrix.conjTranspose (r.pivot_left (-z))
  change (Channel.Saturation.rotate _ (-z.val) * _)ᴴ = _ at h
  rw [Matrix.conjTranspose_mul,Channel.Saturation.rotate_adj,neg_neg,
    Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose] at h
  have hv : star (angleUnit ∘ (-z.val)) = angleUnit ∘ z.val := by
    funext i
    change star (angleUnit (-z.val i)) = angleUnit (z.val i)
    rw [Channel.Saturation.star_angle,neg_neg]
  change (N.rotated r.Q p)ᴴ * r.pivot p z =
    Matrix.diagonal (star (angleUnit ∘ (-z.val))) * (N.rotated r.Q p)ᴴ at h
  rwa [hv] at h

theorem pivot_commute_grid (H : Pauli.Physical S) (W : N.Profile p) (z : r.AxisAngle p)
    (mask : Finset W.L.I) : Commute (r.pivot p z ⊗ₖ r.pivot p z) (W.L.gate mask) := by
  let Q := r.pivot p z ⊗ₖ r.pivot p z
  have iso : Qᴴ * Q = 1 := by
    unfold Q
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,r.pivot_iso,Matrix.one_kronecker_one]
  have h : Q * W.L.gate mask * Qᴴ = W.L.gate mask := r.pivot_grid_gate H W z mask
  show Q * W.L.gate mask = W.L.gate mask * Q
  calc
    _ = (Q * W.L.gate mask * Qᴴ) * Q := by rw [Matrix.mul_assoc,iso,Matrix.mul_one]
    _ = _ := congrArg (· * Q) h

theorem pivot_commute_sector (H : Pauli.Physical S) (W : N.Profile p) (z : r.AxisAngle p)
    (j : W.J) : Commute (r.pivot p z) (W.E j) := by
  let Q := r.pivot p z
  have h : Q * W.E j * Qᴴ = W.E j := r.pivot_sector H W z j
  show Q * W.E j = W.E j * Q
  calc
    _ = (Q * W.E j * Qᴴ) * Q := by rw [Matrix.mul_assoc,r.pivot_iso,Matrix.mul_one]
    _ = _ := congrArg (· * Q) h

end Holant.Pauli.Sites.Toral
