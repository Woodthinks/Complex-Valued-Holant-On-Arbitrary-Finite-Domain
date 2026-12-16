import Holant.ChannelLabels

/-!
# Transport of the matrix units across a cut

A state-preserving isomorphism transports the projections, their connecting
partial isometries and the weights on the shared labels. For a projection
channel the coefficients of Φ(B) are then explicit normalized state traces.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners

variable [DecidableEq X] {A : SA X} {P Q H D : Op X}

variable [DecidableEq Y] {V : K → Matrix X Y ℂ} {L : Labels}

theorem forward_backward {B : Op X} (hb : S V B = B) :
    phi V (phi (adj V) B) = B := (S_eq V B).symm.trans hb

theorem backward_forward {B : Op Y} (hb : S (adj V) B = B) :
    phi (adj V) (phi V B) = B := by
  rw [S_eq, adj_adj] at hb
  exact hb

theorem forward_atom (h : Supported V) {P : Op Y} (hp : Atom (fixed h.adjoint) P) :
    Atom (fixed h) (phi V P) := by
  have hpf : S (adj V) P = P := hp.mem
  refine ⟨⟨phi_fixed hpf,?_,?_⟩,?_,?_⟩
  · rw [← phi_star,hp.herm]
  · rw [← phi_mul_left h hpf,hp.idem]
  · intro hz
    apply hp.ne_zero
    rw [← backward_forward hpf,hz]
    exact applyK_zero _
  · intro B hb
    have hbf : S V B = B := hb
    obtain ⟨c,hc⟩ := hp.scalar (show phi (adj V) B ∈ fixed h.adjoint from reverse_fixed hbf)
    refine ⟨c,?_⟩
    have he := congrArg (phi V) hc
    rw [phi_mul_right h hpf,phi_mul_left h hpf,forward_backward hbf] at he
    exact he.trans (applyK_smul _ _ _)

theorem forward_leg (h : Supported V) {P Q W : Op Y} (hw : Leg (fixed h.adjoint) P Q W) :
    Leg (fixed h) (phi V P) (phi V Q) (phi V W) := by
  have hmf : S (adj V) W = W := hw.mem
  refine ⟨phi_fixed hmf,?_,?_,?_,?_⟩
  · rw [← phi_mul_right h hmf,hw.left]
  · rw [← phi_mul_left h hmf,hw.right]
  · rw [← phi_star,← phi_mul_left h hmf,hw.target]
  · rw [← phi_star,← phi_mul_right h hmf,hw.source]

theorem forward_commute (h : Supported V) {P : Op Y} (hp : S (adj V) P = P)
    (hc : sigma (adj V) * P = P * sigma (adj V)) :
    sigma V * phi V P = phi V P * sigma V := by
  apply (expectation_state h).commutes (phi_fixed hp)
  intro B hb
  have he := forward_backward (show S V B = B from hb)
  conv => lhs; arg 1; arg 2; arg 2; rw [← he]
  conv => rhs; arg 1; arg 2; arg 1; rw [← he]
  rw [← phi_mul_left h hp, ← phi_mul_right h hp, state_preserving h, state_preserving h,
    ← Matrix.mul_assoc, hc, Matrix.mul_assoc, Matrix.trace_mul_comm P, Matrix.mul_assoc]

theorem phi_sum {I : Type} [Fintype I] (V : K → Matrix X Y ℂ) (B : I → Op Y) :
    phi V (∑ i, B i) = ∑ i, phi V (B i) := by
  simp only [phi, applyK, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

namespace Chart

def forward (h : Supported V) (C : Chart (fixed h.adjoint) (sigma (adj V)) L) :
    Chart (fixed h) (sigma V) L where
  P u := phi V (C.P u)
  W u := phi V (C.W u)
  atom u := forward_atom h (C.atom u)
  commute u := forward_commute h (C.atom u).mem (C.commute u)
  orth u v hne := by
    rw [← phi_mul_left h (show S (adj V) (C.P u) = C.P u from (C.atom u).mem),
      C.orth u v hne]
    exact applyK_zero _
  total := by rw [← phi_sum, C.total, phi_one h]
  leg u := forward_leg h (C.leg u)
  cross := by
    intro u v hne B hb
    have hpf : S (adj V) (C.P u) = C.P u := (C.atom u).mem
    have hqf : S (adj V) (C.P v) = C.P v := (C.atom v).mem
    have hbf : S V B = B := hb
    have he := C.cross hne (show phi (adj V) B ∈ fixed h.adjoint from reverse_fixed hbf)
    have he' := congrArg (phi V) he
    rw [phi_mul_right h hqf,phi_mul_left h hpf,forward_backward hbf] at he'
    exact he'.trans (applyK_zero _)

theorem forward_unit (h : Supported V) (C : Chart (fixed h.adjoint) (sigma (adj V)) L)
    (i : L.Index) (a b : L.Row i) :
    (forward h C).unit i a b = phi V (C.unit i a b) := by
  have he : S (adj V) (C.W ⟨i,a⟩) = C.W ⟨i,a⟩ := (C.leg ⟨i,a⟩).mem
  rw [unit,unit,phi_mul_left h he,phi_star]
  rfl

theorem forward_weight (h : Supported V) (C : Chart (fixed h.adjoint) (sigma (adj V)) L)
    (u : L.Leaf) :
    weight (sigma V) ((forward h C).P u) = weight (sigma (adj V)) (C.P u) :=
  state_preserving h _

theorem corner_trace (C : Chart A D L) (hd : D.PosDef) {B : Op X} (hb : B ∈ A)
    (i : L.Index) (a b : L.Row i) :
    C.P ⟨i,a⟩ * B * C.P ⟨i,b⟩ =
      (trace (D * (C.unit i b a * B)) / weight D (C.P ⟨i,b⟩)) • C.unit i a b := by
  obtain ⟨c,hc⟩ := corner_scalar (C.atom _) (C.unit_leg i a b) hb
  have he : trace (D * (C.unit i b a * B)) = c * weight D (C.P ⟨i,b⟩) := by
    have hu := C.unit_leg i b a
    calc
      _ = trace (D * (C.unit i b a * (C.P ⟨i,a⟩ * B * C.P ⟨i,b⟩))) := by
        rw [← Matrix.mul_assoc (C.unit i b a), ← Matrix.mul_assoc (C.unit i b a), hu.right,
          ← Matrix.mul_assoc D _ (C.P ⟨i,b⟩), Matrix.trace_mul_comm _ (C.P ⟨i,b⟩),
          ← Matrix.mul_assoc (C.P ⟨i,b⟩) D, ← C.commute, Matrix.mul_assoc D (C.P ⟨i,b⟩), ← Matrix.mul_assoc (C.P ⟨i,b⟩), hu.left]
      _ = _ := by
        rw [hc, Matrix.mul_smul, C.unit_mul, ite_eq_left (rfl : a = a), C.unit_self, Matrix.mul_smul, Matrix.trace_smul]
        rfl
  rw [hc, he, mul_div_cancel_right₀ _ (weight_pos hd (C.atom _)).ne']

theorem forward_expansion (h : Supported V) (hs : IsProjection V)
    (C : Chart (fixed h.adjoint) (sigma (adj V)) L) (B : Op Y) :
    phi V B = ∑ i, ∑ a : L.Row i, ∑ b : L.Row i,
      (trace (sigma (adj V) * (C.unit i b a * B)) / weight (sigma (adj V)) (C.P ⟨i,b⟩)) •
        (forward h C).unit i a b := by
  have hb : phi V B ∈ fixed h := (idempotent_iff_range_fixed h).mp hs B
  rw [(forward h C).expansion (phi V B) hb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  have hu : S (adj V) (C.unit i b a) = C.unit i b a := (C.unit_leg i b a).mem
  rw [(forward h C).corner_trace h.target hb, forward_weight, forward_unit, ← phi_mul_left h hu,
    state_preserving h, forward_unit]

end Chart
end Corners
end Holant.Channel