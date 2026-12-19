import Holant.ScalarPinnedTrace
import Holant.ClassicalRelations

/-! After a paired change of coordinates, the displayed scalar of an
integral tensor is the reduction of the finite sum on its labelled fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Many.Local
open Matrix
open scoped Classical

variable {C D V R T : Type} [Fintype C] {I : V → Type} [Fintype V]
  (pin : (Σ v,I v) ≃ C × Bool)

def labelledSum [Fintype D] [CommSemiring R] (B : C → Type) (M : ∀ c, B c → D → Prop)
    [∀ c j x, Decidable (M c j x)] (a : ∀ c, B c) (f : ∀ v, (I v → D) → R) : R :=
  ∑ x : C → D, if ∀ c, M c (a c) (x c) then ∏ v, f v (layout pin (x,x) v) else 0

theorem labelledSum_map {B : C → Type} [Fintype D] [CommSemiring R] [CommSemiring T]
    (φ : R →+* T) (M : ∀ c, B c → D → Prop)
    [∀ c j x, Decidable (M c j x)] (a : ∀ c, B c) (f : ∀ v, (I v → D) → R) :
    φ (labelledSum pin B M a f) = labelledSum pin B M a (fun v x => φ (f v x)) := by
  simp only [labelledSum,map_sum,apply_ite φ,map_zero,map_prod]

variable [Fintype D] [DecidableEq D] [DecidableEq C] [DecidableEq V]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]

theorem trace_labelled (U : Many.Group C D) {B : C → Type} (a : ∀ c, B c)
    (M : ∀ c, B c → D → Prop) [∀ c j x, Decidable (M c j x)]
    (E : ∀ c, B c → Matrix D D ℂ) (f : ∀ v, (I v → D) → ℂ)
    (h : ∀ c j, (U c).val * E c j * (U c).inv =
      Matrix.diagonal (fun x => if M c j x then 1 else 0)) :
    trace (Pauli.Change.kron (fun c => E c (a c)) * tensor pin f) =
      labelledSum pin B M a (act pin U f) := by
  let X := Pauli.Change.kron (fun c => E c (a c))
  let Y := tensor pin f
  let u := Many.total U
  have he : u.val * X * u.inv = Matrix.diagonal (fun x : C → D => ∏ c, if M c (a c) (x c) then 1 else 0) := by
    change Pauli.Change.kron (fun c => (U c).val) * X * Pauli.Change.kron (fun c => (U c).inv) = _
    rw [show X = Pauli.Change.kron (fun c => E c (a c)) from rfl,
      Pauli.Change.kron_mul,Pauli.Change.kron_mul]
    simp only [h,Channel.Filtration.Positive.kron_diagonal]
  have ht : trace (X * Y) = trace ((u.val * X * u.inv) * (u.val * Y * u.inv)) := by
    rw [Matrix.mul_assoc (u.val * X),← Matrix.mul_assoc u.inv,← Matrix.mul_assoc u.inv,
      Units.inv_val,Matrix.one_mul,← Matrix.mul_assoc,
      Matrix.trace_mul_comm (u.val * X * Y) u.inv,
      ← Matrix.mul_assoc u.inv,← Matrix.mul_assoc u.inv,Units.inv_val,Matrix.one_mul]
  change trace (X * Y) = _
  rw [ht,he,← show Many.act U Y = u.val * Y * u.inv from rfl,← tensor_act]
  change (∑ x : C → D, (Matrix.diagonal
    (fun x : C → D => ∏ c, if M c (a c) (x c) then (1 : ℂ) else 0) *
    tensor pin (act pin U f)) x x) = _
  simp only [Matrix.diagonal_mul, tensor,Matrix.of_apply,labelledSum]
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  by_cases hx : ∀ c, M c (a c) (x c)
  · rw [ite_eq_left hx,Finset.prod_eq_one (fun c _ => ite_eq_left (hx c)),one_mul]
  · push Not at hx
    obtain ⟨c,hc⟩ := hx
    have h₀ : (∏ e, if M e (a e) (x e) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)
    rw [h₀,zero_mul,ite_eq_right (fun e => hc (e c))]

end Holant.Many.Local

namespace Holant.Pauli.Sites.Selection
open ClassicalSum Many.Local
open Matrix Channel Cook.Directed Conditional Change Assembly
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {C D O k V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [CommRing O] [Field k] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] [DecidableEq V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (pin : (Σ v,I v) ≃ C × Bool) (s : C → Σ v,I v)
  (φ : O →+* ℂ) (ρ : O →+* k)

theorem labelled_residue (H : Physical S) (Q : ∀ v,I v → Placement C D D)
    (ht : Tied pin (fun c => N.position (s c)) Q)
    (f : ∀ v, (I v → D) → ℂ) (hf : ∀ v, Available (Q v) S (f v))
    (U : Many.Group C D) (M : ∀ c, W.J (s c) → D → Prop)
    [∀ c j x, Decidable (M c j x)]
    (hu : ∀ c j, (U c).val * (W.item (s c)).E j * (U c).inv =
      Matrix.diagonal (fun x => if M c j x then 1 else 0))
    (a : ∀ v, (I v → D) → O) (ha : ∀ v x, φ (a v x) = act pin U f v x) :
    ((W.catalog.family H).withPins.family).residue φ ρ s
      (fun y => labelledSum pin (W.J ∘ s) M y (fun v x => ρ (a v x))) := by
  refine ⟨fun y => labelledSum pin (W.J ∘ s) M y a,?_,?_⟩
  · change ((W.catalog.family H).withPins.family).has s
      (fun y => φ (labelledSum pin (W.J ∘ s) M y a))
    have he (y : Tuple W.J s) :
        φ (labelledSum pin (W.J ∘ s) M y a) = W.spectral pin s f y := by
      rw [labelledSum_map,show (fun v x => φ (a v x)) = act pin U f from funext fun v => funext (ha v)]
      exact (trace_labelled pin U y M _ f hu).symm
    simp only [he]
    exact W.spectral_in_pinned_family pin s Q f H ht hf
  · funext y
    exact (labelledSum_map pin ρ M y a).symm

end Holant.Pauli.Sites.Selection
