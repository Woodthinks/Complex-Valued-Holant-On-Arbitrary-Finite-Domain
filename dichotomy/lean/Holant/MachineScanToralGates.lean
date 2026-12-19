import Holant.ClassicalToralAdd
import Holant.ClassicalToralSector
import Holant.ChannelFlagSaturatedEdge
import Holant.ChannelFlagGaugedRead

/-! A product action on the slots commutes with the partial exchanges.
Applied to a toral direction, this holds at every intermediate profile,
including the empty mask and the register projections. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Slot
open Matrix Channel Change
open scoped Classical Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {T : I → Type}
  [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)] [∀ i,Nonempty (T i)]

omit [Fintype X] [∀ i,Nonempty (T i)] in
theorem swap_commute_product (s : Finset I) (A : ∀ i, Op (T i)) :
    Commute (flipGate (swap T s)) (kron A ⊗ₖ kron A) := by
  show flipGate (swap T s) * (kron A ⊗ₖ kron A) = (kron A ⊗ₖ kron A) * flipGate (swap T s)
  ext ⟨x,y⟩ ⟨z,w⟩
  rw [flip_mul,mul_flip]
  change ((∏ i, A i (if i ∈ s then y i else x i) (z i)) *
      ∏ i, A i (if i ∈ s then x i else y i) (w i)) =
    ((∏ i, A i (x i) (if i ∈ s then w i else z i)) *
      ∏ i, A i (y i) (if i ∈ s then z i else w i))
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi,mul_comm]

omit [∀ i,Nonempty (T i)] in
theorem exchange_commute_product (s : Finset I) (V : Matrix X (Config T) ℂ)
    (Q : Op X) (c : ℂ) (A : ∀ i,Op (T i))
    (left : Q * V = V * (c • kron A)) (right : Vᴴ * Q = (c • kron A) * Vᴴ) :
    Commute (Q ⊗ₖ Q) (exchange V s) := by
  let S := flipGate (swap T s)
  let Q₂ := Q ⊗ₖ Q
  let V₂ := V ⊗ₖ V
  let A₂ := (c • kron A) ⊗ₖ (c • kron A)
  have l : Q₂ * V₂ = V₂ * A₂ := by
    change (Q ⊗ₖ Q) * (V ⊗ₖ V) = (V ⊗ₖ V) * ((c • kron A) ⊗ₖ (c • kron A))
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,left]
  have r : V₂ᴴ * Q₂ = A₂ * V₂ᴴ := by
    change (V ⊗ₖ V)ᴴ * (Q ⊗ₖ Q) = ((c • kron A) ⊗ₖ (c • kron A)) * (V ⊗ₖ V)ᴴ
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,right]
  have commute : A₂ * S = S * A₂ := by
    change ((c • kron A) ⊗ₖ (c • kron A)) * S = S * ((c • kron A) ⊗ₖ (c • kron A))
    simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.smul_mul,Matrix.mul_smul]
    exact congrArg (c • c • ·) (swap_commute_product s A).symm.eq
  change Q₂ * (V₂ * S * V₂ᴴ) = (V₂ * S * V₂ᴴ) * Q₂
  calc
    _ = V₂ * (A₂ * S) * V₂ᴴ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc V₂]
    _ = V₂ * (S * A₂) * V₂ᴴ := by rw [commute]
    _ = _ := by simp only [Matrix.mul_assoc,r]

omit [Fintype X] [∀ i,Nonempty (T i)] in
theorem exchange_product_basis (V : Matrix X (Config T) ℂ) (s : Finset I)
    (A : ∀ i,Op (T i)) (hA : ∀ i, A i * (A i)ᴴ = 1) :
    exchange (V * kron A) s = exchange V s := by
  let K := kron A ⊗ₖ kron A
  have iso : K * Kᴴ = 1 := by
    have h : kron A * (kron A)ᴴ = 1 := by rw [kron_star,kron_mul]; simp only [hA,kron_one]
    change (kron A ⊗ₖ kron A) * (kron A ⊗ₖ kron A)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]
  change expand ((V * kron A) ⊗ₖ (V * kron A)) (flipGate (swap T s)) = exchange V s
  rw [Matrix.mul_kronecker_mul,← expand_comp]
  have fixed : expand K (flipGate (swap T s)) = flipGate (swap T s) := by
    rw [expand,(swap_commute_product s A).symm.eq,Matrix.mul_assoc,iso,Matrix.mul_one]
  rw [fixed]
  rfl

end Holant.Pauli.Slot

namespace Holant.Pauli.Slot.Toral
open Matrix Channel Change Gauge Channel.Saturation
open scoped Classical Kronecker

variable {I X K : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype K] [DecidableEq K] {T : I → Type}
  [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)] [∀ i,Nonempty (T i)]
  {U : Matrix X K ℂ} {V : Matrix X (Config T) ℂ}
  {F : ∀ i,Rot (T i)} {L : Submodule ℝ (K → ℝ)} {t : Config T → K}

omit [∀ i,Nonempty (T i)] in
theorem Fits.angle_columns (h : Fits U V F L t) (g : Products U V L)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hs : U * Uᴴ * V = V)
    {p : K → ℝ} (hp : p ∈ L) :
    ∃ (c : ℂ) (A : ∀ i,Op (T i)), star c * c = 1 ∧
      (∀ i,A i * (A i)ᴴ = 1) ∧ rotate U p * columns V F = c • (columns V F * kron A) := by
  obtain ⟨b,y,hy⟩ := h.additive g hv hs hp
  let A (i : I) := Matrix.diagonal (angleUnit ∘ y i)
  have iso (i : I) : A i * (A i)ᴴ = 1 := by
    rw [show A i = Matrix.diagonal (angleUnit ∘ y i) by rfl,
      Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst b
      simpa only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply,Function.comp_apply,mul_comm]
        using angleUnit_star (y i a)
    · simp [hab]
  have held : U * Uᴴ * columns V F = columns V F := by
    rw [columns,← Matrix.mul_assoc,hs]
  have hmove : rotate U p * columns V F =
      expand U (Matrix.diagonal (angleUnit ∘ p)) * columns V F := by
    calc
      _ = rotate U p * (U * Uᴴ * columns V F) := by rw [held]
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rotate_columns U p hu,expand]
  have weights : Matrix.diagonal (angleUnit ∘ p ∘ t) = angleUnit b • kron A := by
    change _ = angleUnit b • kron (fun i => Matrix.diagonal (angleUnit ∘ y i))
    rw [Channel.Filtration.Positive.kron_diagonal]
    ext a e
    by_cases same : a = e
    · subst e
      simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,Function.comp_apply,
        hy,angle_add,angle_sum]
    · simp [same]
  refine ⟨angleUnit b,A,angleUnit_star b,iso,?_⟩
  rw [hmove,h.action hs hp angleUnit,weights,Matrix.mul_smul]

omit [∀ i,Nonempty (T i)] in
theorem Fits.angle_exchange (h : Fits U V F L t) (g : Products U V L)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hs : U * Uᴴ * V = V)
    {p : K → ℝ} (hp : p ∈ L) (mask : Finset I) :
    expand (rotate U p ⊗ₖ rotate U p) (exchange V mask) = exchange V mask := by
  obtain ⟨c,A,hc,iso,left⟩ := h.angle_columns g hu hv hs hp
  have frames (i : I) : (F i).val * (F i).valᴴ = 1 := rot_right (F i)
  have move : exchange (rotate U p * V) mask = exchange (rotate U p * columns V F) mask := by
    rw [columns,← Matrix.mul_assoc,exchange_product_basis _ _ _ frames]
  rw [show expand (rotate U p ⊗ₖ rotate U p) (exchange V mask) =
      exchange (rotate U p * V) mask from by
        rw [exchange,expand_comp,← Matrix.mul_kronecker_mul]
        rfl]
  rw [move,left,Channel.Filtration.ReplayOp.Spin.exchange_phase _ hc,
    exchange_product_basis _ _ _ iso,columns,exchange_product_basis _ _ _ frames]

theorem Fits.angle_projector (h : Fits U V F L t) (g : Products U V L)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hs : U * Uᴴ * V = V)
    {p : K → ℝ} (hp : p ∈ L) :
    expand (rotate U p) (V * Vᴴ) = V * Vᴴ := by
  have e := h.angle_exchange g hu hv hs hp ∅
  rw [exchange_empty,expand_pair] at e
  have traces : trace (expand (rotate U p) (V * Vᴴ)) = trace (V * Vᴴ) :=
    expand_trace (rotate_iso U p hu) _
  have eq := congrArg (Channel.Filtration.ReplayOp.trR (X := X) (Y := X)) e
  rw [Channel.Filtration.ReplayOp.trR_product,Channel.Filtration.ReplayOp.trR_product,traces] at eq
  have live : trace (V * Vᴴ) ≠ 0 := by
    rw [Matrix.trace_mul_comm,hv,Matrix.trace_one]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact smul_right_injective (Op X) live eq

end Holant.Pauli.Slot.Toral

namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V] {I : V → Type}
  [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral) {p : Σ v,I v}

theorem pivot_grid_gate (H : Pauli.Physical S) (W : N.Profile p) (z : r.AxisAngle p)
    (mask : Finset W.L.I) :
    expand (r.pivot p z ⊗ₖ r.pivot p z) (W.L.gate mask) = W.L.gate mask := by
  simp only [Slot.Grid.gate,expand_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨F,t,h⟩ := r.frames_at W j H
  exact h.angle_exchange (r.products W j H) (N.rotated_iso r.Q p)
    (W.L.iso j) (r.occupied W j) z.property mask

theorem pivot_sector (H : Pauli.Physical S) (W : N.Profile p) (z : r.AxisAngle p) (j : W.J) :
    expand (r.pivot p z) (W.E j) = W.E j := by
  obtain ⟨F,t,h⟩ := r.frames_at W j H
  rw [← W.L.supp j]
  exact h.angle_projector (r.products W j H) (N.rotated_iso r.Q p)
    (W.L.iso j) (r.occupied W j) z.property

theorem varying_grid_gate (H : Pauli.Physical S) (W : N.Profile p) (z : r.PhaseList)
    (U : (Σ v,I v) → Op D) (mask : Finset W.L.I) :
    expand (r.varying U z p ⊗ₖ r.varying U z p) (W.L.gate mask) =
      expand (U p ⊗ₖ U p) (W.L.gate mask) := by
  rw [varying,Matrix.mul_kronecker_mul,← expand_comp,r.pivot_grid_gate H W (z p) mask]

def magnitudePivot (p : Σ v,I v) (z : r.AxisAngle p) : Op D :=
  1 - N.active p + Slot.Toral.tilt (N.rotated r.Q p) z.val

theorem magnitudePivot_grid_gate (H : Pauli.Physical S) (W : N.Profile p)
    (z : r.AxisAngle p) (mask : Finset W.L.I) :
    Commute (r.magnitudePivot p z ⊗ₖ r.magnitudePivot p z) (W.L.gate mask) := by
  let Q := r.magnitudePivot p z
  have adj : Qᴴ = Q := by
    change (r.magnitudePivot p z)ᴴ = r.magnitudePivot p z
    rw [magnitudePivot,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      (Slot.Toral.tilt_pos (N.rotated r.Q p) z.val).isHermitian.eq]
    change 1 - (N.maps p.1 p.2 * (N.maps p.1 p.2)ᴴ)ᴴ + _ = 1 - N.active p + _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rfl
  show (Q ⊗ₖ Q) * W.L.gate mask = W.L.gate mask * (Q ⊗ₖ Q)
  simp only [Slot.Grid.gate,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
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
  exact (Slot.exchange_commute_product mask (W.L.V j) Q c A l right).eq

end Holant.Pauli.Sites.Toral
