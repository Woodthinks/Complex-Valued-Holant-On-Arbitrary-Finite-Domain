import Holant.MachineMoments

/-! A compiled transformation of n+1 moments by n linear factors.
The packed evaluation uses two products of polynomial bit width and a
bounded sum. No divisions by differences occur at this stage. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {A : Type} [CommRing A] {d : ℕ} {B : Frame d A}
variable {n : X → ℕ}

theorem Binary.cast {k : X → ℕ} (B : Frame d A) (h : Binary ε ok enc k) :
    Element ε ok enc B (fun x => (k x : A)) :=
  ((Element.const enc B 1).nsmul h).cong (fun _ => by simp)

theorem Element.bound {f : Range n → A} (hn : Unary ε ok enc n)
    (hf : Element ε ok (atIndex enc n) B f) :
    ∃ k : X → ℕ, Unary ε ok enc k ∧ ∀ x i, width B (f ⟨x,i⟩) ≤ k x := by
  obtain ⟨_,⟨p,hp⟩,e⟩ := uniform hn hf
  exact ⟨_,Unary.bound enc p,fun x i => (e x i).trans (hp x)⟩

namespace Moments

theorem limit_program {u w : X → ℕ} (B : Frame d A) (hn : Unary ε ok enc n)
    (hu : Unary ε ok enc u) (hw : Unary ε ok enc w) :
    Binary ε ok enc (fun x => limit B (n x) (u x) (w x)) := by
  have sc := Unary.const (ε := ε) (ok := ok) enc (scale B).bits.length
  have size := ((((Unary.const enc (width B 1)).add (hn.mul (hu.add sc))).add hw).add sc)
  exact (((Binary.const _ 2).pow hn).mul (hn.add (.const _ 1)).binary).mul
    ((Binary.const _ 2).pow size)

variable (r : (x : X) → Fin (n x) → A × A) (v : (x : X) → Fin (n x+1) → A)

theorem packed_program (hn : Unary ε ok enc n)
    (ha : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).1))
    (hb : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).2))
    (hv : Element ε ok (atIndex enc (fun x => n x+1)) B (fun y => v y.1 y.2))
    {R : X → ℕ} (hR : Binary ε ok enc R) :
    Element ε ok enc B (fun x => packed (r x) (v x) (R x)) := by
  have z := hR.cast B
  have m := hn.add (.const _ 1)
  have h₁ := ((z.read Sigma.fst (.base _ n)).mul ha).add hb
  have h₂ := ((z.read Sigma.fst (.base _ (fun x => n x+1))).pow
    ((hn.atBase (fun x => n x+1)).sub (Unary.index _ _))).mul hv
  exact (Element.product (fun x i => (R x : A) * (r x i).1 + (r x i).2) hn h₁).mul
    (Element.sum (fun x j => (R x : A)^(n x-j.val) * v x j) m h₂)

theorem program (hn : Unary ε ok enc n)
    (ha : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).1))
    (hb : Element ε ok (atIndex enc n) B (fun y => (r y.1 y.2).2))
    (hv : Element ε ok (atIndex enc (fun x => n x+1)) B (fun y => v y.1 y.2)) :
    Element ε ok enc B (fun x => transform (r x) (v x)) := by
  obtain ⟨u₁,h₁,b₁⟩ := Element.bound hn ha
  obtain ⟨u₂,h₂,b₂⟩ := Element.bound hn hb
  obtain ⟨w,hw,bw⟩ := Element.bound (hn.add (.const _ 1)) hv
  have h := limit_program B hn (h₁.add h₂) hw
  have q := ((Binary.const _ 2).mul h).add (.const _ 1)
  have hk := packed_program r v hn ha hb hv q
  intro i
  apply (Centered.machine (hk i) h hn).cong
  intro x
  exact recover B (r x) (v x)
    (fun j => (b₁ x j).trans (Nat.le_add_right _ _))
    (fun j => (b₂ x j).trans (Nat.le_add_left _ _))
    (bw x) i

end Moments
end Holant.Oracle
