import Holant.MachineOrbitIndex

/-! Programs for the first-return permutation and number of bare circles.
The minima of bare cycles are detected by a second bounded traversal. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Orbit
open scoped Classical

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {n : X → ℕ}
variable (p : (x : X) → Fin (n x) → Bool) (π : (x : X) → Equiv.Perm (Fin (n x)))
variable (hn : Unary ε ok enc n) (hp : Known ε ok (atIndex enc n) (fun y => p y.1 y.2))
variable (hπ : Unary ε ok (atIndex enc n) (fun y => (π y.1 y.2).val))
include hn hp hπ

theorem compress_program :
    Unary ε ok (atIndex enc (fun x => size (p x)))
      (fun a => (compressed (π a.1) (p a.1) a.2).val) := by
  let m := fun x => size (p x)
  let j := fun y : Range m => ((index (p y.1)).symm y.2).val
  have b := Builds.base (ε := ε) (ok := ok) enc m
  have u := select_program hn hp Sigma.fst Sigma.snd b (Unary.index enc m)
  have first := hπ.read (fun y : Range m => ⟨y.1,j y⟩) (b.field u)
  have move : Unary ε ok (atIndex enc n) (fun y => (stop (π y.1) (p y.1) y.2).val) := by
    apply ((hp.map (· = true)).choose (Unary.index enc n) hπ).cong
    intro y
    unfold stop
    split <;> rfl
  have k := Unary.follow (fun x => stop (π x) (p x)) hn move Sigma.fst
    (fun y => π y.1 (j y)) b first (hn.atBase m)
  exact rank_program hn hp Sigma.fst
    (fun y => settle (π y.1) (p y.1) (π y.1 (j y))) b k

theorem free_program :
    Unary ε ok enc (fun x => Fintype.card (Free (π x) (p x))) := by
  let r := fun y : Range n => n y.1
  let a := fun o : Range r => o.1.1
  let u := fun o : Range r => (⇑(π o.1.1))^[o.2.val] o.1.2
  have b := (Builds.base (ε := ε) (ok := ok) enc n).atBase r
  have j := (Unary.index (ε := ε) (ok := ok) enc n).atBase r
  have v : Unary ε ok (atIndex (atIndex enc n) r) (fun o => (u o).val) :=
    Unary.follow (fun x => ⇑(π x)) hn hπ a (fun o => o.1.2) b j (Unary.index _ _)
  have seen := hp.read (fun o : Range r => ⟨a o,u o⟩) (b.field v)
  let test := fun (y : Range n) (i : Fin (r y)) =>
    p y.1 (u ⟨y,i⟩) = false ∧ y.2 ≤ u ⟨y,i⟩
  have all := Known.allFin test (hn.atBase n) ((seen.map (· = false)).and (j.le v))
  have barely : Known ε ok (atIndex enc n) (fun y => bare (π y.1) (p y.1) y.2) := by
    apply all.iff
    intro y
    constructor
    · intro h i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      exact h k
    · exact fun h i => h _ (mem_cycle _ _ i.val)
  apply (Unary.count (fun x => bare (π x) (p x)) hn barely).cong
  intro x
  unfold Free
  rw [Fintype.card_subtype]

end Holant.Oracle.Orbit
