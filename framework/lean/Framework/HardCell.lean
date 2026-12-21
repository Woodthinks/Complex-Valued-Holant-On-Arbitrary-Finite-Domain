import Framework.HighInputs

/-! The positive example in column Q fails the directed test already
on a one-vertex test of one original label. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Examples
open Structure BinaryFactors _root_.Holant.Directed BinaryCode

theorem positive_label (x : Port → D) :
    extra .hard (x ∘ order)=Bouquet.weighted (Bouquet.H Prod.snd) x := by
  let i := x (false,false)
  let j := x (false,true)
  let k := x (true,false)
  let l := x (true,true)
  change (↑(if i.1=j.1 ∧ k.1=l.1 then 1 else (0:ℕ))) *
      ((↑(if i.2=j.2 ∧ k.2=l.2 then 1 else (0:ℕ)):ℂ)*Bouquet.H Prod.snd i k) =
    if i=j ∧ k=l then Bouquet.H Prod.snd i k else 0
  simp only [Prod.ext_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  split_ifs <;> simp_all

def positive_gadget (r : Row) : Gadget (lang r .hard) :=
  Glue.rename (input r .hard) order

theorem failure (r : Row) : ¬Passes (lang r .hard) := by
  intro h
  have a := h (positive_gadget r)
  have k : (positive_gadget r).eval=Bouquet.weighted (Bouquet.H Prod.snd) := by
    funext x
    unfold positive_gadget
    erw [Glue.eval_rename,input_eval]
    exact positive_label x
  rw [k] at a
  exact Bouquet.fails Prod.snd (i := ((0,0):D)) (b := ((0,1):D)) zero_ne_one a

theorem hard_Q (r : Row) : InColumn (lang r .hard) .Q := failure_column (failure r)

end Holant.Framework.Examples
