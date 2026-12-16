import Holant.TableMoment
import Holant.TableSolve

/-!
# Simultaneous replacement in the stack model

A query at each of polynomially many sample vectors is sufficient for
any target in the span of their synchronous powers. All the coefficients
used by the algorithm are computed uniformly. The existence proof for the
span relation supplies no advice to the machine.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Oracle.Exact
open Holant.Interpolation Matrix

variable {X I : Type} [Fintype I] {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {A : Type} [CommRing A] {d : ℕ} {B : Frame d A} {φ : A →+* ℂ}
  {n r : X → ℕ}

theorem simultaneous (inj : Function.Injective φ) (hn : Unary ε ok enc n)
    (hr : Unary ε ok enc r) (w : (x : X) → Fin (n x) → I → ℂ) (v : X → I → ℂ)
    (L : (x : X) → Module.Dual ℂ ((Fin (r x) → I) → ℂ))
    (hw : ∀ i, Exact ε ok (atIndex enc n) B φ (fun y => w y.1 y.2 i))
    (hc : ∀ i, Exact ε ok (atIndex enc n) B φ (fun y => star (w y.1 y.2 i)))
    (hv : ∀ i, Exact ε ok enc B φ (fun x => v x i))
    (span : ∀ x, ∃ c : Fin (n x) → ℂ,
      ∑ i, c i • power (r x) (w x i) = power (r x) (v x))
    (query : Exact ε ok (atIndex enc n) B φ
      (fun y => L y.1 (power (r y.1) (w y.1 y.2)))) :
    Exact ε ok enc B φ (fun x => L x (power (r x) (v x))) := by
  obtain ⟨b,hb,hinv⟩ := FieldAccess.solve_scaled (G := fun x => gram (r x) (w x)) inj hn
    (gram_table (w := w) hr hw hc)
  let S := fun x => b x • Leverrier.solve (b x • gram (r x) (w x))
  let t := fun x => moments (r x) (w x) (v x)
  have he := FieldAccess.mul_vector (M := S) (u := t) hn hinv
    (moment_vector (w := w) (v := v) hr hc hv)
  exact (Exact.sum (fun x i => (S x *ᵥ t x) i * L x (power (r x) (w x i)))
    hn (he.mul query)).cong fun x =>
      functional_recovery _ _ _ (L x) (span x) (hb x)

end Holant.Oracle.Exact
