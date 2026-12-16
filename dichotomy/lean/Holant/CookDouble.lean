import Holant.CookDirected
import Holant.CookDiagonal

/-!
# A bundle used as a single wire

Duplicating every slot gives a typed implementation of an arbitrary
two-wire gate. Any fixed numbering of bundle states may be used.
The physical permutation acts on whole bundles and leaves local slot
numbers unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Channel Channel.Mixing

variable {C L D J X : Type} (A : Bundle C)

def Bundle.double : Bundle C where
  port c := Bool × A.port c

def doubleBasis (f : State A D ≃ J) : State A.double D ≃ J × J where
  toFun x := (f (fun c p => x c (false,p)), f (fun c p => x c (true,p)))
  invFun a c p := if p.1 then f.symm a.2 c p.2 else f.symm a.1 c p.2
  left_inv x := by
    funext c p
    rcases p with ⟨_|_,i⟩ <;> simp
  right_inv a := by simp

def expand (f : State A D ≃ J) (T : TwoWire.Gate J) : Gate A.double D :=
  T.submatrix (doubleBasis A f) (doubleBasis A f)

theorem expand_one [Fintype C] [DecidableEq C] [DecidableEq D] [DecidableEq J]
    (f : State A D ≃ J) : expand A f 1 = 1 := by
  classical
  ext i j
  simp [expand,Matrix.one_apply]

def doubleNet (G : TwoWire L) : Net A.double L where
  n := G.n
  label := G.label
  wire c := ((Equiv.prodAssoc (Fin G.n) Bool (A.port c)).symm.trans
    (G.wire.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

def splitStates (n : ℕ) (f : State A D ≃ J) :
    (Fin n → State A.double D) ≃ (Fin n × Bool → J) :=
  ((Equiv.refl _).arrowCongr (doubleBasis A f)).trans (TwoWire.unpair n J)

theorem double_value [Fintype C] [DecidableEq C] [Fintype D] [Fintype J]
    (G : TwoWire L) (f : State A D ≃ J) (T : L → TwoWire.Gate J) :
    (doubleNet A G).value (fun i => expand A f (T i)) = G.value T := by
  refine Fintype.sum_equiv (splitStates A G.n f) _ _ ?_
  intro x
  apply Finset.prod_congr rfl
  intro i _
  have e (p : Fin G.n × Bool) : splitStates A G.n f x p =
      f (fun c s => x p.1 c (p.2,s)) := by rcases p with ⟨_,_|_⟩ <;> rfl
  simp only [e]
  rfl

variable {ε : Bool} {ok : Answer → Prop} {R : Presentation ℂ}

theorem double_program {enc : X → Word} {G : X → TwoWire L}
    (h : TwoWire.Available ε ok enc G) :
    Available ε ok enc (fun x => doubleNet A (G x)) :=
  ⟨h.order,h.tag,fun _ p => h.next p.1,fun _ p => (h.side p.1).map (fun b => (b,p.2))⟩

variable [Fintype C] [DecidableEq C] [Fintype D] [Fintype J]

theorem to_wires (f : State A D ≃ J) {T : L → TwoWire.Gate J}
    (s : Solver ε ok R (fun i => expand A f (T i))) :
    TwoWire.Solver ε ok R T := by
  intro X enc G h
  exact (s _ (double_program A h)).cong (fun x => double_value A (G x) f T)

theorem hard_of_expansion {S I : Type} [Fintype I] [DecidableEq J]
    {P : I → Op J} {W : Matrix I I ℝ} {e answer : S → Word}
    (f : State A D ≃ J) (legal : ∃ a, Matches e answer a)
    (h : DiagonalGraph P W) (w : ∀ i j, Fractional R.map (W i j : ℂ))
    (s : Solver true (Matches e answer) R
      (fun i => expand A f (TwoWire.withId (graphArray P W) i))) :
    Hard e answer :=
  TwoWire.hard_of_diagonal legal h w (to_wires A f s)

end Holant.Cook.Directed
