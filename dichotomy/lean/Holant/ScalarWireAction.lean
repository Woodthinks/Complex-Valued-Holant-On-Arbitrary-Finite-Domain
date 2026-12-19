import Holant.ScalarDensityRead

/-! Reshuffling the matrix-wire copy produces the two conjugate actions
on the ket and its dual while retaining the original label register. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Cook.Directed.Placement
open Matrix Channel Bundle
open scoped Classical Kronecker

variable {C D X Y J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [Fintype J] {A : Bundle C} {S : Set (Gate A D)}
  (P : Placement C D X) (Q : Placement C D Y)

def wireAction (M : Op (X × X)) : Op (X × X) :=
  Register.reverseLast (Channel.shuffle M)

theorem wireAction_outer [Fintype X] (M : Op X) :
    wireAction (outer M) = M ⊗ₖ M.map star := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem encode_wireAction (M : Op (X × X)) :
    (P.pair P.dual).encode (wireAction M) =
      relabel (transfer P.sign) (transfer P.exit) ((P.pair P.dual).encode M) := by
  rw [wireAction,encode_reverse,encode_shuffle]

theorem Allows.wire_control {E : J → Op Y} {M : J → Op (X × X)}
    (h : (Q.pair (P.pair P.dual)).Allows S (Register.control E M)) :
    (Q.pair (P.pair P.dual)).Allows S (Register.control E (fun j => wireAction (M j))) := by
  let T := P.pair P.dual
  let a : Match (Q.pair T).bundle (Q.pair T).bundle :=
    fun c => Equiv.sumCongr (Equiv.refl _) (transfer P.sign c)
  let b : Match (Q.pair T).bundle (Q.pair T).bundle :=
    fun c => Equiv.sumCongr (Equiv.refl _) (transfer P.exit c)
  have he : (Q.pair T).encode (Register.control E (fun j => wireAction (M j))) =
      relabel a b ((Q.pair T).encode (Register.control E M)) := by
    ext x y
    let xl := (separate Q.bundle T.bundle D x).1
    let xr := (separate Q.bundle T.bundle D x).2
    let yl := (separate Q.bundle T.bundle D y).1
    let yr := (separate Q.bundle T.bundle D y).2
    change Register.control E (fun j => wireAction (M j)) (Q.view xl yl,T.view xr yr)
        (Q.view yl xl,T.view yr xr) =
      Register.control E M (Q.view xl yl,T.view (Bundle.pull (transfer P.sign) xr)
        (Bundle.pull (transfer P.exit) yr))
        (Q.view yl xl,T.view (Bundle.pull (transfer P.exit) yr) (Bundle.pull (transfer P.sign) xr))
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (Q.encode (E j) xl yl * ·) (congrArg (fun N => N xr yr) (P.encode_wireAction (M j)))
  rw [Allows,he]
  exact OpenCone.relabel h a b

end Holant.Cook.Directed.Placement

namespace Holant.Pauli.Conditional
open Matrix Channel Cook.Directed Assembly Change
open scoped Classical Kronecker

variable {C D I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [DecidableEq I] {B V J : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (V i)]
  {A : Bundle C} {S : Set (Gate A D)}
  {P : ∀ i, Placement C D (B i)} {Q : ∀ i, Placement C D (V i)}
  {E : ∀ i, J i → Op (B i)} {F : ∀ i, J i → Op (V i)}

theorem controlled_family (H : Physical S)
    (h : ∀ i, ((P i).pair (Q i)).Allows S (Register.control (E i) (F i))) :
    ((arena P).pair (arena Q)).Allows S (Register.control (family E) (family F)) := by
  have he : Register.control (family E) (family F) =
      (kron (fun i => Register.control (E i) (F i))).submatrix (zip B V) (zip B V) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [Register.control,family,kron,Matrix.sum_apply,Matrix.of_apply,
      Matrix.submatrix_apply,Matrix.kronecker_apply,Fintype.prod_sum,← Finset.prod_mul_distrib]
    rfl
  rw [he]
  exact (arena_pair P Q).move (kron_gate H _ h)

end Holant.Pauli.Conditional

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Pauli.Change Pauli.Assembly Cook.Directed
open scoped Classical Kronecker

variable {C D W E : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  (pin : (Σ v,I v) ≃ E × Bool) (P : E → Placement C D D) (Q : ∀ v,I v → Placement C D D)
  (f : ∀ v, (I v → D) → ℂ)

theorem wire_readout (H : Pauli.Physical S) (h : Tied pin P Q)
    (hf : ∀ v, Available (Q v) S (f v))
    {J : E → Type} [∀ e, Fintype (J e)] {B : ∀ e, J e → Channel.Op (D × D)}
    (b : ∀ e, Display.Code S (Pauli.Physical.matrices (P e)) (B e)) :
    (arena (fun e => Pauli.Physical.matrices (P e))).Allows S
      (Display.diag (family B)
        (fun j => trace (family (fun e j => Placement.wireAction (B e j)) j * wireDensity pin f))) := by
  have he := controlled_family H (fun e => Placement.Allows.wire_control (P e) _ (b e).copy)
  have hOne : (arena (fun e => Pauli.Physical.matrices (P e))).Allows S 1 :=
    Placement.allows_one H.identity H.ports
  have hTrace := (he.mul (hOne.pair (wireDensity_available pin P Q f H h hf))).left
  rw [Register.control,Matrix.sum_mul,left_sum] at hTrace
  simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one,left_tensor,Display.diag] at hTrace ⊢
  exact hTrace

omit [DecidableEq D] [Nonempty D] in
theorem wire_expectation (M : E → Channel.Op D) :
    trace (kron (fun e => Placement.wireAction (Channel.outer (M e))) * wireDensity pin f) =
      ∏ v, ∑ x : I v → D, ∑ y : I v → D, star (f v x) * f v y *
        ∏ i : I v, if (pin ⟨v,i⟩).2 then star (M (pin ⟨v,i⟩).1 (x i) (y i))
          else M (pin ⟨v,i⟩).1 (x i) (y i) := by
  let e : (E → D × D) ≃ Assignment I D :=
    (zip (fun _ : E => D) (fun _ : E => D)).symm.trans (layout pin)
  let R (v : W) (x y : I v → D) :=
    ∏ i : I v, if (pin ⟨v,i⟩).2 then star (M (pin ⟨v,i⟩).1 (x i) (y i))
      else M (pin ⟨v,i⟩).1 (x i) (y i)
  have loop (x y : E → D × D) :
      kron (fun c => Placement.wireAction (Channel.outer (M c))) x y =
        ∏ v, R v (e x v) (e y v) := by
    simp only [Placement.wireAction_outer,kron,Matrix.of_apply]
    change (∏ c, M c (x c).1 (y c).1 * star (M c (x c).2 (y c).2)) = _
    let m (c : E × Bool) := if c.2 then
      star (M c.1 (x c.1).2 (y c.1).2) else M c.1 (x c.1).1 (y c.1).1
    have hp : (∏ c, M c (x c).1 (y c).1 * star (M c (x c).2 (y c).2)) = ∏ c, m c := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool,m,Bool.false_eq_true,ite_false,ite_true,mul_comm]
    rw [hp,← pin.prod_comp,Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
    have ce (z : E → D × D) : e z v i =
        if (pin ⟨v,i⟩).2 then (z (pin ⟨v,i⟩).1).2 else (z (pin ⟨v,i⟩).1).1 := rfl
    dsimp only [R,m]
    rw [ce x,ce y]
    cases (pin ⟨v,i⟩).2 <;> rfl
  have hh (x y : E → D × D) :
      wireDensity pin f y x = (∏ v, f v (e y v)) * star (∏ v, f v (e x v)) := rfl
  change (∑ x, ∑ y, kron (fun e => Placement.wireAction (Channel.outer (M e))) x y *
    wireDensity pin f y x) = ∏ v, ∑ x, ∑ y, star (f v x) * f v y * R v x y
  simp only [loop,hh,star_prod]
  simp only [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro x
  apply Fintype.sum_equiv e
  intro y
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by ac_rfl

end Holant.Many.Local
