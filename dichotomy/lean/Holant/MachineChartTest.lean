import Holant.MachineChart
import Holant.MachineFieldVectors

/-!
# Local equation testing

An arbitrary fixed expression natural in commutative rings can be
evaluated in a machine field by symbolic substitution at integer
polynomial variables. The cost polynomial may depend on the expression.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
variable {X : Type} {K : X → Type} {enc : X → Word} {e : Index K}

namespace Index

def columns (e : Index K) (B : Type) [Fintype B] : Index (fun x => B → K x) :=
  (e.power (Fintype.card B)).rename (fun x =>
    Equiv.arrowCongr (Fintype.equivFin B) (Equiv.refl (K x)))

variable {B : Type} [Fintype B] {ε : Bool} {ok : Answer → Prop}

theorem columns_clock (g : e.Clock ε ok enc) (B : Type) [Fintype B] :
    (e.columns B).Clock ε ok enc := power_clock g _

theorem columns_item (g : e.Clock ε ok enc) (v : ∀ x, B → K x) :
    (e.columns B).Item ε ok enc v ↔ ∀ b, e.Item ε ok enc (fun x => v x b) := by
  let u := fun x i => v x ((Fintype.equivFin B).symm i)
  change (e.power (Fintype.card B)).Item ε ok enc u ↔ _
  rw [power_item g]
  constructor
  · intro h b
    exact (h (Fintype.equivFin B b)).cong (fun x =>
      congrArg (v x) ((Fintype.equivFin B).symm_apply_apply b))
  · exact fun h i => h _

end Index

namespace Chart
open MvPolynomial

variable {A B J : Type} [∀ x, CommRing (K x)] (g : e.RingOps false (fun _ => True) enc)
variable {v : ∀ x, B → K x} {a : ∀ x, A → K x}

abbrev Read (enc : X → Word) {K : X → Type} (e : Index K) (v : ∀ x, B → K x) :=
  ∀ i, e.Item false (fun _ => True) enc (fun x => v x i)

include g

theorem eval (h : Read enc e v) (p : MvPolynomial B ℤ) :
    e.Item false (fun _ => True) enc (fun x => aeval (v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [aeval_C,algebraMap_int_eq]
    cases z with
    | ofNat n => simpa using g.nat (Unary.const enc n)
    | negSucc n => simpa using g.neg (g.nat (Unary.const enc (n+1)))
  | add p q hp hq =>
    exact (g.add hp hq).cong (fun _ => (map_add _ _ _).symm)
  | mul_X p j hp =>
    exact (g.mul hp (h j)).cong (fun _ => by rw [map_mul,aeval_X])

theorem System.entry (E : System A B J) (ha : Read enc e a) (hv : Read enc e v) (j : J) :
    e.Item false (fun _ => True) enc (fun x => E.run (a x) (v x) j) := by
  let b := fun x => Sum.elim (a x) (v x)
  have hb : Read enc e b := fun i => Sum.rec (motive := fun i =>
    e.Item false (fun _ => True) enc (fun x => b x i)) ha hv i
  let u : A → MvPolynomial (A ⊕ B) ℤ := MvPolynomial.X ∘ Sum.inl
  let w : B → MvPolynomial (A ⊕ B) ℤ := MvPolynomial.X ∘ Sum.inr
  refine (eval g hb (E.run u w j)).cong (fun x => ?_)
  have r := E.map (aeval (b x) : MvPolynomial (A ⊕ B) ℤ →ₐ[ℤ] K x).toRingHom u w j
  simpa only [u,w,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Function.comp_def,
    aeval_X,b,Sum.elim_inl,Sum.elim_inr] using r

theorem System.test (E : System A B J) [Fintype J] (ha : Read enc e a) (hv : Read enc e v) :
    Tests enc (fun x => E.Holds (a x) (v x)) :=
  Known.all (p := fun x i => E.run (a x) (v x) i = 0)
    (fun i => (E.entry g ha hv i).eq g.zero)

end Chart
end Holant.Oracle
