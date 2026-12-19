import Holant.CookRouting
import Holant.CookGraphHard

/-!
# A permutation cover realizing the score

Real sheets form one cycle per vertex. The auxiliary sheets form a
single anchor cycle. On low slots π fixes every sheet. On high slots π
transposes the ordered pair of vertices, switching sheets to the other
layer exactly when the pair is allowed. The inverse tests the original
ordered pair, which also handles asymmetric constraints.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Sheets
open Routing
open scoped Classical

variable (t : Task)

def base := t.n + 2
def gap := t.n * base t
def slots := base t + t.n * gap t
def row := t.n * slots t
def half := t.n * row t
def order := 2 * half t

abbrev Row := Fin t.n × Fin (slots t)
abbrev Half := Fin t.n × Row t
abbrev Sheet := Bool × Half t
abbrev Spins := Bool × (Fin t.n → Bool)

def rowNo : Row t ≃ Fin (row t) := finProdFinEquiv

def halfNo : Half t ≃ Fin (half t) :=
  (Equiv.prodCongr (Equiv.refl _) (rowNo t)).trans finProdFinEquiv

def number : Sheet t ≃ Fin (order t) :=
  (Equiv.prodCongr Diagram.loopNo (halfNo t)).trans finProdFinEquiv

def turn (i j : Fin t.n) (b : Bool) := if t.bad i j then b else !b

theorem turn_turn (i j : Fin t.n) (b : Bool) : turn t i j (turn t i j b) = b := by
  by_cases h : t.bad i j <;> simp [turn,h]

def cross : Equiv.Perm (Sheet t) where
  toFun
    | (b,i,j,k) => if k.val < base t then (b,i,j,k) else (turn t i j b,j,i,k)
  invFun
    | (b,i,j,k) => if k.val < base t then (b,i,j,k) else (turn t j i b,j,i,k)
  left_inv := by
    rintro ⟨b,i,j,k⟩
    by_cases h : k.val < base t <;> simp [h,turn_turn]
  right_inv := by
    rintro ⟨b,i,j,k⟩
    by_cases h : k.val < base t <;> simp [h,turn_turn]

def chain : Equiv.Perm (Sheet t) where
  toFun
    | (false,i,z) => (false,i,cycle (rowNo t) z)
    | (true,z) => (true,cycle (halfNo t) z)
  invFun
    | (false,i,z) => (false,i,(cycle (rowNo t)).symm z)
    | (true,z) => (true,(cycle (halfNo t)).symm z)
  left_inv := by rintro ⟨_|_,i,z⟩ <;> simp
  right_inv := by rintro ⟨_|_,i,z⟩ <;> simp

def instanceCover : Cover := cover (number t) (cross t) (chain t)

def spin (a : Spins t) (b : Bool) (i : Fin t.n) := if b then a.1 else a.2 i
def color (a : Spins t) (s : Sheet t) : Bool := spin t a s.1 s.2.1

def vertex : Fin t.n := ⟨0,t.positive.trans t.small⟩
def start : Row t := (vertex t,⟨0,by unfold slots base; omega⟩)

theorem injective : Function.Injective (color t) := by
  intro a b h
  exact Prod.ext (congrFun h (true,vertex t,start t))
    (funext fun i => congrFun h (false,i,start t))

theorem invariant (a : Spins t) (j : Sheet t) : color t a (chain t j) = color t a j := by
  rcases j with ⟨_|_,i,z⟩ <;> rfl

theorem complete (f : Sheet t → Bool) (hf : ∀ j, f (chain t j) = f j) :
    ∃ a : Spins t, color t a = f := by
  refine ⟨(f (true,vertex t,start t),fun i => f (false,i,start t)),?_⟩
  funext s
  rcases s with ⟨_|_,i,z⟩
  · exact cycle_constant (rowNo t) (fun w => f (false,i,w))
      (fun w => hf (false,i,w)) (start t) z
  · exact cycle_constant (halfNo t) (fun w => f (true,w))
      (fun w => hf (true,w)) (vertex t,start t) (i,z)

theorem partition : (instanceCover t).value Bouquet.T =
    ∑ c, ∏ j, Bouquet.table (color t c j) (color t c (cross t j)) :=
  Routing.evaluate _ _ _ _ (injective t) (invariant t) (complete t)

end Holant.Cook.Sheets
