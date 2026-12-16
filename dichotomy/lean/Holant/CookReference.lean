import Holant.CookFibre
import Holant.CookUniform

/-!
# A shared reference wire

A guard tests equality of the reference sector with the first data
wire. The following gate already enforces equality with the second.
There are two sites per original gate and just one internal position.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire
open Oracle Holant.Cook.Directed

variable {D L : Type}

abbrev pairPorts : Bundle Unit where
  port _ := Bool

def basis (D : Type) : State pairPorts D ≃ D × D where
  toFun x := (x () false,x () true)
  invFun y _ b := (fun t : Bool => if t then y.2 else y.1) b
  left_inv x := by funext _ b; cases b <;> rfl
  right_inv _ := rfl

def paired (M : Gate D) : Directed.Gate pairPorts D :=
  M.submatrix (basis D) (basis D)

theorem paired_one [DecidableEq D] : paired (1 : Gate D) = 1 := by
  ext a b
  simp [paired,Matrix.one_apply]

def flatten (G : Directed.Net pairPorts L) : TwoWire L := ⟨G.n,G.label,G.wire ()⟩

def assignment (n : ℕ) (D : Type) : (Fin n → State pairPorts D) ≃ (Fin n × Bool → D) where
  toFun x p := x p.1 () p.2
  invFun y i _ p := y (i,p)
  left_inv _ := rfl
  right_inv _ := rfl

theorem flatten_value [Fintype D] (G : Directed.Net pairPorts L) (T : L → Gate D) :
    G.value (fun i => paired (T i)) = (flatten G).value T := by
  refine Fintype.sum_equiv (assignment G.n D) _ _ ?_
  intro x
  rfl

theorem Solver.paired [Fintype D] {ε : Bool} {ok : Answer → Prop}
    {R : Presentation ℂ} {T : L → Gate D} (s : Solver ε ok R T) :
    Directed.Solver ε ok R (fun i => TwoWire.paired (T i)) := by
  intro X enc H p
  have g : Available ε ok enc (fun x => flatten (H x)) :=
    ⟨p.order,p.tag,p.next (),p.side ()⟩
  exact (s _ g).cong (fun x => (flatten_value (H x) T).symm)

namespace Fibre

abbrev triple : Bundle Unit where
  port _ := Option Bool

abbrev inner : Bundle Unit where
  port _ := Unit

def entry : Bool × Bool ≃ Unit ⊕ Option Bool where
  toFun p := match p with
    | (false,false) => .inr (some false)
    | (false,true) => .inr none
    | (true,false) => .inl ()
    | (true,true) => .inr (some true)
  invFun p := match p with
    | .inl _ => (true,false)
    | .inr none => (false,true)
    | .inr (some b) => (b,b)
  left_inv := by rintro ⟨_|_,_|_⟩ <;> rfl
  right_inv := by rintro (_|(_|(_|_))) <;> rfl

def exit : Bool × Bool ≃ Unit ⊕ Option Bool where
  toFun p := match p with
    | (false,false) => .inl ()
    | (false,true) => .inr none
    | (true,b) => .inr (some b)
  invFun p := match p with
    | .inl _ => (false,false)
    | .inr none => (false,true)
    | .inr (some b) => (true,b)
  left_inv := by rintro ⟨_|_,_|_⟩ <;> rfl
  right_inv := by rintro (_|(_|(_|_))) <;> rfl

def guard (b : Bool) : Block pairPorts triple inner Bool Bool where
  label t := if t then b else false
  entry _ := entry
  exit _ := exit

def loopState (D : Type) : D ≃ State inner D where
  toFun x _ _ := x
  invFun y := y () ()
  left_inv _ := rfl
  right_inv _ := rfl

variable {I : Type} {B : I → Type} [Fintype I] [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
variable (V : ∀ l, Gate (B l))
open scoped Classical

def gate (b : Bool) : Gate (Σ l, B l) := direct (fun l => withId (V l) b)

def checked (b : Bool) : Directed.Gate triple (Σ l, B l) :=
  (guard b).value (fun t => paired (gate V t))

theorem checked_apply (b : Bool) (x y : State triple (Σ l, B l)) :
    checked V b x y =
      if x () none = y () none ∧ (x () (some false)).1 = (x () none).1 then
        gate V b (x () (some false),x () (some true))
          (y () (some false),y () (some true))
      else 0 := by
  rw [checked,Block.value,Matrix.of_apply,← (loopState _).sum_comp]
  simp only [Fintype.prod_bool]
  change (∑ z, gate V b (z,x () (some true)) (y () (some false),y () (some true)) *
    direct (B := B) (fun _ => 1) (x () (some false),x () none) (z,y () none)) = _
  rw [Finset.sum_eq_single_of_mem (x () (some false)) (Finset.mem_univ _)]
  · simp [direct_control,mul_ite]
  · intro z _ h
    simp [direct_control,Ne.symm h]

end Fibre
end Holant.Cook.TwoWire
