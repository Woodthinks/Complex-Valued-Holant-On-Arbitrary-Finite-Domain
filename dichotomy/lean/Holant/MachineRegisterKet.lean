import Holant.MachineRegisterProgram

/-!
# Computing a transformed local ket entry
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register.Program
open Oracle Matrix
attribute [local instance] portFinite portDecidable portGroup

variable {X Y : Type} {enc : X → Word} {code : Y → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Index K}
  {R : ∀ x, Register (K x)} {d w : ℕ}
  {a : ∀ x, (R x).Enumeration} {c : ∀ x, (R x).Lettering}
  (h : Program enc e R a c d w)

include h in
theorem slots (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    ShapeRead code w d (n := fun y => (R (t y)).r (i y))
      (fun y j => Fintype.card (Port (R (t y)).p (R (t y)).D (i y) j)) where
  arity := h.arity t i ht hi
  short _ := h.short _ _
  bound _ _ := h.narrow _ _
  value := by
    intro Z src q j hq hj
    have g := h.endAt (t ∘ q) (fun s => i (q s)) j (ht.read _ hq) (hi.read _ hq) hj
    exact (h.alphabet (t ∘ q) (fun z => ((R (t (q z))).p ⟨i (q z),j z⟩).1) (ht.read q hq) g.1).1

variable
  (b : e.RingOps false (fun _ => True) enc)

include h b in
theorem transformed (t : Y → X) (i : ∀ y, Fin (R (t y)).v)
    (z : ∀ y, Mixed.State (R (t y)).p (R (t y)).G (i y))
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val))
    (hz : Positions code (fun y => hereG (R := R (t y)) (c (t y)) (i y)) z) :
    (e.pull t).Item false (fun _ => True) code (fun y => (R (t y)).ket (i y) (z y)) := by
  simp only [Register.ket,transform,Matrix.mulVec,dotProduct]
  apply (h.slots t i ht hi).sum (b.read t ht)
    (fun y => hereD (R := R (t y)) (a (t y)) (i y))
  intro Z src q v hq hv
  have eq := ht.read q hq
  have iq := hi.read q hq
  have bq := b.read (t ∘ q) eq
  apply bq.mul
  · simp only [Oracle.Chart.Weyl.kron,Matrix.of_apply]
    apply bq.product (h.arity (t ∘ q) (fun s => i (q s)) eq iq)
    intro W name p j hp hj
    let r := t ∘ q ∘ p
    let u := fun s => i (q (p s))
    have he := eq.read _ hp
    have g := h.endAt r u j he (iq.read _ hp) hj
    have c' := h.chart r (fun s => ((R (r s)).p ⟨u s,j s⟩).1)
      (fun s => v (p s) (j s)) (fun s => z (q (p s)) (j s)) he g.1
      (hv p j hp hj) (hz (q ∘ p) j (hq.read p hp) hj)
    apply (Index.Item.choose (g.2.map (· = true)) c'.1 c'.2).cong
    intro s
    simp only [into,u,r,Function.comp_apply]
    split <;> rfl
  · exact bq.mul (bq.inv (h.scalar (t ∘ q) (fun s => i (q s)) eq iq)) (h.ket (t ∘ q) (fun s => i (q s)) v eq iq hv)

end Holant.Quadratic.Mixed.WeylNetwork.Register.Program
