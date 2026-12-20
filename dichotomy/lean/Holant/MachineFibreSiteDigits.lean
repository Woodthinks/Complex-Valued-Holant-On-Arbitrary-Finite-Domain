import Holant.MachineFibreDigitColumn
import Holant.ResidueTerminalVisitBranchAxes
import Holant.MachineTerminalRetainedSlice

/-! Physical incidences distinguish both ends of a loop. The numerical trace
therefore changes exactly two formal digits, including at repeated vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 135000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle.Chart.Weyl PhysicalLayout Oracle.Modular.TerminalProjectors.VisitBranch
open scoped Classical

variable {D P : Type} {a : ℕ} (s : Data D) (v : s.W) (k : s.I v ≃ P)

def portDigit (z : P × Fin a → ℕ) (t : FormalEnd s a) : ℕ :=
  if h : (s.formalIncidence t).1 = v then
    z (k (cast (congrArg s.I h) (s.formalIncidence t).2),s.formalSlot t)
  else 0

theorem portDigit_at (z : P × Fin a → ℕ) (t : FormalEnd s a) (i : s.I v)
    (hit : s.formalIncidence t = ⟨v,i⟩) :
    s.portDigit v k z t = z (k i,s.formalSlot t) := by
  unfold portDigit
  have hv := congrArg Sigma.fst hit
  rw [dite_eq_left hv]
  have hi : cast (congrArg s.I hv) (s.formalIncidence t).2 = i :=
    eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj hit).2)
  rw [hi]

private theorem port_not_axis (x : FormalEnd s a) (i : s.I v)
    (hit : s.formalIncidence x = ⟨v,i⟩)
    {t : FormalEnd s a} (h : (s.formalIncidence t).1 = v) (ne : t ≠ x) :
    (k (cast (congrArg s.I h) (s.formalIncidence t).2),s.formalSlot t) ≠
      (k i,s.formalSlot x) := by
  intro eq
  apply ne
  have sameSlot := congrArg Prod.snd eq
  refine formal_end_ext s t x ?_ sameSlot
  rw [hit]
  have same := k.injective (congrArg Prod.fst eq)
  exact Sigma.ext h ((cast_heq _ _).symm.trans (heq_of_eq same))

variable [Fintype P] [DecidableEq P] {d : P × Fin a → Type} [∀ i,Nonempty (d i)]

theorem portDigit_moves {x y : FormalEnd s a} (i j : s.I v)
    (hx : s.formalIncidence x = ⟨v,i⟩) (hy : s.formalIncidence y = ⟨v,j⟩)
    {r u : P × Fin a} (ex : (k i,s.formalSlot x) = r) (ey : (k j,s.formalSlot y) = u)
    (ne : r ≠ u) (col : PairRest (D:=d) r u) (digit : ∀ t,d t → ℕ) :
    MovingDigits (fun b c => s.portDigit v k (fun t =>
      digit t ((pairWord (D:=d) r u ne).symm ((b,c),col) t))) x y (digit r) (digit u) := by
  constructor
  · intro b c
    rw [s.portDigit_at v k _ x i hx,ex]
    exact congrArg (digit r) (pairWord_coordinates (D:=d) r u ne b c col).1
  · intro b c
    rw [s.portDigit_at v k _ y j hy,ey]
    exact congrArg (digit u) (pairWord_coordinates (D:=d) r u ne b c col).2.1
  · intro t nx ny b c b' c'
    unfold portDigit
    split
    next h =>
        let q := (k (cast (congrArg s.I h) (s.formalIncidence t).2),s.formalSlot t)
        have nr : q ≠ r := (port_not_axis s v k x i hx h nx).trans_eq ex
        have nu : q ≠ u := (port_not_axis s v k y j hy h ny).trans_eq ey
        let l : ({r,u}ᶜ : Finset (P × Fin a)) := ⟨q,by simp [nr,nu]⟩
        exact congrArg (digit q) (((pairWord_coordinates (D:=d) r u ne b c col).2.2 l).trans
          ((pairWord_coordinates (D:=d) r u ne b' c' col).2.2 l).symm)
    next => rfl

end Holant.Channel.Filtration.Data
