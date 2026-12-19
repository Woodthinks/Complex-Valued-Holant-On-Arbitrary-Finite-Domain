import Holant.MachineExchange

/-!
# The computational exchange and center operations

The internal factors, dimensions and matrix units can vary from one
machine input to another. Only the fixed physical size bound and a
membership test for the transported algebra enter the calculation.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
variable {X H : Type} [Fintype H] {enc : X → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Index K}
  (g : e.RingOps false (fun _ => True) enc)
include g
namespace Multiplicity
variable {Q : ∀ x, Matrix H H (K x)}

theorem value (t : ℕ) :
    e.Item false (fun _ => True) enc (fun x => weight (K x) t) :=
  g.pow (g.inv (g.nat (Unary.const _ t))) (Unary.const _ 2)

theorem selected (h : MatRead enc e Q) (b : ℕ) (s : List ℕ) :
    MatRead enc e (fun x => filter (Q x) b s) := by
  induction s with
  | nil => exact h
  | cons c cs ih =>
    exact MatRead.smul g (MatRead.minus g (MatRead.mul g (MatRead.mul g h h) ih)
      (MatRead.smul g ih (value g c))) (g.inv (g.sub (value g b) (value g c)))

theorem program (h : MatRead enc e Q) (d : ℕ) :
    MatRead enc e (fun x => recover d (Q x)) :=
  MatRead.sum g (I := Fin (d+1))
    (M := fun x b => (b.val : K x) • filter (Q x) b (rest d b))
    (fun b => MatRead.smul g (selected g h b (rest d b)) (g.nat (Unary.const _ b.val)))

end Multiplicity

namespace Pieces
variable {I : X → Type} [∀ x, Fintype (I x)] {A : ∀ x, I x → Type}
  [∀ x i, Fintype (A x i)] [∀ x i, DecidableEq (A x i)]
  {D : ∀ x i, A x i → A x i → Matrix H H (K x)} {m : ∀ x, I x → ℕ}
  {d : ℕ} [DecidableEq H]

theorem program (h : ∀ x, Pieces (D x) (m x)) (bounded : ∀ x i, m x i ≤ d)
    (sep : ∀ x, Multiplicity.Distinct (K x) d)
    (mem : Membership enc e (fun x T => T ∈ Space (entries (D x)))) :
    MatRead enc e (fun x => swap (D x)) ∧ MatRead enc e (fun x => equal (D x)) := by
  have q := Projection.compute g mem (fun x => (h x).projected)
  have r : MatRead enc e (fun x => swap (D x)) := by
    have c := Multiplicity.program g q d
    rwa [show (fun x => Multiplicity.recover d (normalized (D x) (m x))) =
      (fun x => swap (D x)) from funext fun x => (h x).recovered (sep x) (bounded x)] at c
  have u := MatRead.mul g r r
  exact ⟨r,by rwa [show (fun x => swap (D x) * swap (D x)) = (fun x => equal (D x)) from
    funext fun x => (h x).swapped] at u⟩

end Pieces

variable {A B C : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype C]

theorem Pushed.known {F : ∀ x, Matrix (A × B) C (K x)}
    (hf : MatRead enc e F) : Membership enc e (fun x => Pushed (F x)) :=
  fun r _ hr hv => Pushed.test (g.read r hr) (hf.read r hr) hv

theorem Pushed.restricted {F : ∀ x, Matrix (A × B) C (K x)} {S : ∀ x, Matrix A A (K x)}
    (hf : MatRead enc e F) (hs : MatRead enc e S) :
    Membership enc e (fun x D => D * S x = D ∧ Pushed (F x) D) :=
  fun r _ hr hv => ((MatRead.mul (g.read r hr) hv (hs.read r hr)).eq hv).and
    (Pushed.known g hf r _ hr hv)

end Holant.Oracle.Chart
