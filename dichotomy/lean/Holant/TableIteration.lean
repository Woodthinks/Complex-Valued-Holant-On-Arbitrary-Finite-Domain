import Holant.TableOperations
import Holant.TableWidth

/-! Polynomial time for integer powers and division-free Le Verrier
iteration. Order, exponent and table contents can all vary with the input. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Oracle.Access

open Holant.Leverrier
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {n : X → ℕ} {A : Type} [CommRing A] {d : ℕ} {B : Frame d A}
  {M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) A} {r k : X → ℕ}

theorem iterate (R : (x : X) → ℕ → Matrix (Fin (n x)) (Fin (n x)) A)
    (hn : Unary ε ok enc n) (hr : Unary ε ok enc r)
    (h₀ : Access ε ok enc B (fun x => R x 0))
    (step : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i : Y → ℕ),
      (∀ y, i y < r (a y)) → Builds ε ok code (fun y => enc (a y)) →
      Unary ε ok code i → Access ε ok code B (fun y => R (a y) (i y)) →
      Access ε ok code B (fun y => R (a y) (i y + 1)))
    (hk : PolyCost (fun x => (enc x).length) k)
    (hf : ∀ x, ∀ i ≤ r x, Fits B (R x i) (k x)) :
    Access ε ok enc B (fun x => R x (r x)) := by
  have c := PolyCost.const (fun x => (enc x).length)
  have wrap {f g : X → ℕ} (a : PolyCost (fun x => (enc x).length) f)
      (b : PolyCost (fun x => (enc x).length) g) :=
    a.mul (((c 2).mul b).add (c 1))
  have len := wrap hn.size (wrap hn.size (wrap (c d) (((c 3).mul hk).add (c 1))))
  apply parse
  apply Builds.scan (fun x t => serialize B (R x t)) hr (h₀.build hn) ?_ len
    (fun x i hi => (hf x i hi).length)
  intro Y code a i hi ha hu hs
  exact build (hn.read a ha) (step a i hi ha hu (parse hs))

theorem pow (hn : Unary ε ok enc n) (hr : Unary ε ok enc r)
    (h : Access ε ok enc B M) : Access ε ok enc B (fun x => M x ^ r x) := by
  obtain ⟨w,hw,hw'⟩ := uniform hn h
  have c := PolyCost.const (fun x => (enc x).length)
  have b := (c (width B 1)).add (hr.size.mul ((hn.size.add hw).add (c (scale B).bits.length)))
  apply iterate (fun x i => M x ^ i) hn hr _ _ b
  · intro x i hi
    exact (Fits.pow (M := M x) (hw' x) i).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hi) _)
  · simp only [pow_zero]
    exact unit _ _ _
  · intro Y code a i _ ha _ hs
    simp only [pow_succ]
    exact mul (M := fun y => M (a y) ^ i y) (N := fun y => M (a y))
      (hn.read a ha) (@hs) (read h a ha)

theorem stages (hn : Unary ε ok enc n) (hr : Unary ε ok enc r)
    (h : Access ε ok enc B M) (le : ∀ x, r x ≤ n x) :
    Access ε ok enc B (fun x => stage (M x) (r x)) := by
  obtain ⟨w,hw,hw'⟩ := uniform hn h
  have c := PolyCost.const (fun x => (enc x).length)
  have b := (c (width B 1)).add (hr.size.mul (((((c 2).mul hn.size).add hw).add
    (c (scale B).bits.length)).add (c 2)))
  apply iterate (fun x i => stage (M x) i) hn hr _ _ b
  · intro x i hi
    exact (Fits.stages (M := M x) (hw' x) i (hi.trans (le x))).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hi) _)
  · simp only [stage]
    exact unit _ _ _
  · intro Y code a i _ ha hi hs
    simp only [stage]
    exact next (M := fun y => M (a y)) (N := fun y => stage (M (a y)) (i y))
      hi (hn.read a ha) (read h a ha) (@hs)

theorem pivots (hn : Unary ε ok enc n) (hr : Unary ε ok enc r)
    (h : Access ε ok enc B M) (le : ∀ x, r x ≤ n x) :
    Element ε ok enc B (fun x => pivot (M x) (r x)) :=
  trace (M := fun x => M x * stage (M x) (r x)) hn (mul (M := M) (N := fun x => stage (M x) (r x)) hn (@h) (stages hn hr h le))

end Holant.Oracle.Access
