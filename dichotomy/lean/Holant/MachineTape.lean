import Holant.MachineAccumulator

/-! Typed records for deterministic algorithms with instance-dependent data. -/

set_option autoImplicit false
namespace Holant.Oracle
open Encoding

abbrev Counts {X : Type} (enc : X → Word) (n : X → ℕ) := Unary false (fun _ => True) enc n
abbrev Tests {X J : Type} (enc : X → Word) (f : X → J) := Known false (fun _ => True) enc f

variable {X Y : Type} {enc : X → Word} {code : Y → Word}

theorem Builds.same {ε : Bool} {ok : Answer → Prop} {u v : X → Word}
    (h : Builds ε ok enc u) (k : Builds ε ok enc v) :
    Known ε ok enc (fun x => u x = v x) := by
  let n := fun x => (u x).length
  have j := Unary.index (ε := ε) (ok := ok) enc n
  have t := Known.allFin (fun x i => (u x)[i.val]? = (v x)[i.val]?) (Unary.length h)
    (((h.atBase n).get j).eq ((k.atBase n).get j))
  apply (((Unary.length h).eq (Unary.length k)).and t).iff
  intro x
  constructor
  · rintro ⟨hl,hg⟩
    apply List.ext_getElem hl
    intro i hi hj
    have e := hg ⟨i,hi⟩
    simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using e
  · intro e
    simp [e]

/-- The bits produced by an ordinary polynomial-time program represent v
according to the supplied pointwise encoding. -/
def Tape (enc : X → Word) {A : X → Type} (a : ∀ x, A x → Word) (v : ∀ x, A x) : Prop :=
  Computes enc (fun x => a x (v x))

namespace Tape

def pair {A B : Type} (a : A → Word) (b : B → Word) (v : A × B) :=
  push (a v.1) (b v.2)

def opt {A : Type} (a : A → Word) : Option A → Word
  | none => []
  | some u => true :: a u

def err {A B : Type} (a : A → Word) (b : B → Word) : Except A B → Word
  | .error u => false :: a u
  | .ok v => true :: b v

def array {A : Type} (a : A → Word) (l : List A) : Word :=
  push (unary l.length) (pack (l.map a))

def number {n : ℕ} (i : Fin n) := unary i.val

def bit (b : Bool) : Word := [b]

variable {A B C : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {c : ∀ x, C x → Word}
variable {v w : ∀ x, A x} {u : ∀ x, B x}

theorem build (h : Tape enc a v) : Computes enc (fun x => a x (v x)) := h

theorem onInput (a : ∀ x, A x → Word) (v : ∀ x, A x) :
    Tape (fun x => a x (v x)) a v := Builds.identity _

theorem read (h : Tape enc a v) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Tape code (fun y => a (r y)) (fun y => v (r y)) :=
  h.build.read r hr

theorem cong (h : Tape enc a v) (e : ∀ x, v x = w x) : Tape enc a w :=
  funext e ▸ h

theorem cast (h : Tape enc a v) (e : ∀ x, a x (v x) = b x (u x)) : Tape enc b u :=
  h.build.congr e

theorem eq (h : Tape enc a v) (k : Tape enc a w) (inj : ∀ x, Function.Injective (a x)) :
    Tests enc (fun x => v x = w x) := (h.build.same k.build).iff (fun x => (inj x).eq_iff)

theorem choose {p : X → Prop} [∀ x, Decidable (p x)]
    (hp : Tests enc p) (h : Tape enc a v) (k : Tape enc a w) :
    Tape enc a (fun x => if p x then v x else w x) := by
  apply (hp.select h.build k.build).congr
  intro x
  dsimp only
  split <;> rfl

theorem cases (p : X → Prop) (hp : Tests enc p)
    (h : Tape (fun y : {x // p x} => enc y.val) (fun y => a y.val) (fun y => v y.val))
    (k : Tape (fun y : {x // ¬p x} => enc y.val) (fun y => a y.val) (fun y => v y.val)) :
    Tape enc a v := Builds.cases p hp h k

theorem of_pair (h : Tape enc a v) (k : Tape enc b u) :
    Tape enc (fun x => pair (a x) (b x)) (fun x => (v x,u x)) := h.build.field k.build

theorem fst {t : ∀ x, A x × B x} (h : Tape enc (fun x => pair (a x) (b x)) t) :
    Tape enc a (fun x => (t x).1) := h.build.fst

theorem snd {t : ∀ x, A x × B x} (h : Tape enc (fun x => pair (a x) (b x)) t) :
    Tape enc b (fun x => (t x).2) := h.build.snd

theorem finite {n : X → ℕ} {i : ∀ x, Fin (n x)}
    (h : Tape enc (fun x => number (n := n x)) i) : Counts enc (fun x => (i x).val) := h

theorem bool {f : X → Bool} (h : Tape enc (fun _ => bit) f) : Tests enc f :=
  h.build.head.map (fun t => t.getD false)

theorem of_bool {f : X → Bool} (h : Tests enc f) : Tape enc (fun _ => bit) f :=
  h.output bit

end Tape
end Holant.Oracle
