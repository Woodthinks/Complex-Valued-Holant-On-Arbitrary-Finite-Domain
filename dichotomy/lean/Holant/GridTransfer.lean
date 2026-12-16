import Holant.GridProgram
import Holant.TableInterpolation

/-! The word interpolation reduction, including stack time and coefficient
heights. Matrices in a grid are always evaluated on the right input V.
The circuit for grid queries is allowed to receive arbitrary unary powers. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Oracle

open Holant.Interpolation Matrix
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {A : Type} [CommRing A] {d : ℕ} {B : Frame d A} {φ : A →+* ℂ}
  {r : X → ℕ}

def Includes (φ : A →+* ℂ) (M : Matrix D E ℂ) :=
  ∀ i j, Fractional φ (M i j) ∧ Fractional φ (star (M i j))

omit [DecidableEq E] in
theorem Exact.interpolate_grid (inj : Function.Injective φ) (hr : Unary ε ok enc r)
    (l : List (Matrix D D ℂ)) (V T : Matrix D E ℂ)
    (L : (x : X) → Module.Dual ℂ ((Fin (r x) → D × E) → ℂ))
    (hl : ∀ M ∈ l, Includes φ M) (hv : Includes φ V) (ht : ∀ i j, Fractional φ (T i j))
    (span : ∀ q, ∃ c : (Fin l.length → Fin (Interpolation.width D E q+1)) → ℂ,
      ∑ e, c e • power q (tab (grid (Interpolation.width D E q) l e * V)) = power q (tab T))
    (query : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (N : Y → ℕ)
      (e : (y : Y) → Fin l.length → Fin (N y+1)),
      Builds ε ok code (fun y => enc (a y)) →
      (∀ i, Unary ε ok code (fun y => (e y i).val)) →
      Exact ε ok code B φ (fun y => L (a y)
        (power (r (a y)) (tab (grid (N y) l (e y) * V))))) :
    Exact ε ok enc B φ (fun x => L x (power (r x) (tab T))) := by
  let N := fun x => Interpolation.width D E (r x)
  let n := fun x => (N x+1)^l.length
  let w := fun x (k : Fin (n x)) => tab (grid (N x) l (digits (N x) l.length k) * V)
  have hN : Unary ε ok enc N := (hr.add (.const enc 1)).pow (Fintype.card (D × E))
  have hn : Unary ε ok enc n := (hN.add (.const enc 1)).pow l.length
  apply Exact.simultaneous inj hn hr w (fun _ => tab T) L
  · exact fun p => Exact.grid_list (RingHom.id ℂ) l V (fun M h i j => (hl M h i j).1)
      (fun i j => (hv i j).1) hN p
  · exact fun p => Exact.grid_list (starRingEnd ℂ) l V (fun M h i j => (hl M h i j).2)
      (fun i j => (hv i j).2) hN p
  · exact fun p => Exact.constant enc B (ht p.1 p.2)
  · exact fun x => digits_expansion (fun e => tab (grid (N x) l e * V)) (tab T) (span (r x))
  · have k := Unary.index (ε := ε) (ok := ok) enc n
    have b := (hN.add (.const _ 1)).atBase n
    exact query (fun y : Range n => y.1) (fun y => N y.1)
      (fun y => digits (N y.1) l.length y.2) (Builds.base enc n)
      (fun u => (k.div (b.pow u.val)).mod b)

end Holant.Oracle
