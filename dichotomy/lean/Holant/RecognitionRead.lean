import Holant.RecognitionBasis

/-! Arithmetic and zero tests for vectors in a variable integral basis.
A product coordinate is a double sum of signed integer products. The
two loops use the dimension from the same input as the multiplication
table. -/

set_option autoImplicit false
namespace Holant.Oracle.Recognition

variable {X ι : Type} {t : X → Tables ι} {enc : X → Word}

theorem Access.mul (h : Access enc t) {u v : ∀ x, Fin (t x).n → ℤ}
    (hu : ReadVec enc (n := fun x => (t x).n) u)
    (hv : ReadVec enc (n := fun x => (t x).n) v) :
    ReadVec enc (n := fun x => (t x).n) (fun x => product (t x) (u x) (v x)) := by
  unfold product
  intro Y code a k ha hk
  let n := fun y => (t (a y)).n
  let m := fun z : Range n => n z.1
  let src := fun z : Range m => a z.1.1
  let inner := atIndex (atIndex code n) m
  have hn : Counts code n := h.clock.read a ha
  have base : Computes inner (fun z => enc (src z)) := (ha.atBase n).atBase m
  have ri : Counts inner (fun z => z.1.2.val) :=
    (Unary.index (ε := false) (ok := fun _ => True) code n).atBase m
  have rj : Counts inner (fun z => z.2.val) := Unary.index (atIndex code n) m
  have rk : Counts inner (fun z => (k z.1.1).val) := (hk.atBase n).atBase m
  have entry := ((hu src (fun z => z.1.2) base ri).mul
    (hv src (fun z => z.2) base rj)).mul
    (h.prod src (fun z => z.1.2) (fun z => z.2) (fun z => k z.1.1) base ri rj rk)
  have row := Signed.sum (n := m) (enc := atIndex code n)
    (fun z j => u (a z.1) z.2 * v (a z.1) j * (t (a z.1)).prod z.2 j (k z.1))
    (hn.atBase n) entry
  exact Signed.sum (n := n) (enc := code)
    (fun y i => ∑ j, u (a y) i * v (a y) j * (t (a y)).prod i j (k y)) hn row

theorem Access.test_zero (h : Access enc t) {u : ∀ x, Fin (t x).n → ℤ}
    (hu : ReadVec enc (n := fun x => (t x).n) u) :
    Tests enc (fun x => ∀ i, u x i = 0) := by
  let n := fun x => (t x).n
  exact Known.allFin (fun x i => u x i = 0) h.clock
    (hu (fun z : Range n => z.1) (fun z => z.2)
      (Builds.base enc n) (Unary.index enc n)).zero

end Holant.Oracle.Recognition
