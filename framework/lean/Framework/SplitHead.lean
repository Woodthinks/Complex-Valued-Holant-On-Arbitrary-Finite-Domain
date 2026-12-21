import Framework.SplitterRule

/-! A three-position splitter selects the first letter and the remaining nonempty suffix. The table is determined for every pair of output words. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing


variable {D : Type} {m : ℕ}

def pieces (n : ℕ) : Fin (n+1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (.inl ()) (fun i => .inr i)
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv := by intro i;cases i using Fin.cases <;> rfl
  right_inv := by rintro (⟨⟩|i) <;> rfl

abbrev Step (m : ℕ) := {j : Fin m // j.val+1<m}

variable (i : Step m)

def nextSize : Fin m := ⟨i.val.val+1,i.property⟩

def pairLength : Unit ⊕ Unit → Fin m :=
  Sum.elim (fun _ => one (Nat.zero_lt_of_lt i.val.isLt)) (fun _ => i.val)

def splitIndex : Place (nextSize i) ≃ Letters (pairLength i) :=
  (pieces (i.val.val+1)).trans
    ((Equiv.sumCongr ((Equiv.ofUnique Unit (Fin 1)).trans (Equiv.uniqueSigma (fun _ : Unit => Fin 1)).symm)
      (Equiv.uniqueSigma (fun _ : Unit => Place i.val)).symm).trans
        (Equiv.sumSigmaDistrib (fun y => Place (pairLength i y))).symm)

def gate3 (F : Alphabet D) := splitter F (nextSize i) (pairLength i) (splitIndex i)

def tail (x : Place (nextSize i) → D) (j : Place i.val) := x j.succ

theorem outputs (a : 0<m) (x : Place (nextSize i) → D) :
    out (nextSize i) (pairLength i) (splitIndex i) x =
      Sum.elim (fun _ => single D a (x 0)) (fun _ => ⟨i.val,tail i x⟩) := by
  funext u
  rcases u with ⟨⟩|⟨⟩
  · apply congrArg (Sigma.mk (one a))
    funext k
    change Fin 1 at k
    erw [Subsingleton.elim k 0]
    rfl
  rfl

variable (F : Alphabet D) [DecidableEq D]

theorem detector (a : 0<m) (x : Place (nextSize i) → D) (y z : Word D m) :
    (gate3 i F).value (Sum.elim (fun _ => ⟨nextSize i,x⟩)
      (Sum.elim (fun _ => y) (fun _ => z)))=
        if y=single D a (x 0) ∧ z=⟨i.val,tail i x⟩ then 1 else 0 := by
  split
  next t =>
    obtain ⟨rfl,rfl⟩ := t
    rw [← outputs]
    exact one_output F _ _ _ _
  next t =>
    by_contra h
    have u := only_output F (nextSize i) (pairLength i) (splitIndex i) x _ h
    rw [outputs i a x] at u
    exact t ⟨congrFun u (.inl ()),congrFun u (.inr ())⟩

end Holant.Framework.Packing
