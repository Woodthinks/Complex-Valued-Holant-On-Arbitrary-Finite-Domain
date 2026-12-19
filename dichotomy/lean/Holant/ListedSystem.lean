import Holant.ListCases
import Holant.LinearProgramOutput
import Holant.ChannelFlagLP

/-!
# Compiling a homogeneous system given its entries

The input supplies just the distinct row and variable names and a
coefficient routine. Splitting signed variables and adjoining the slack
matrix are done uniformly, including systems with no rows or variables.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Poly
open Oracle Oracle.Book

def columns {A B : Type} (a : Book A) (b : Book B) : Book (Columns A B) :=
  union a (union a b)

variable {X : Type} {enc : X → Word} {U V : X → Type}
  {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)} {m : ∀ x, V x → Row (U x)}

abbrev Ints (enc : X → Word) := Signed false (fun _ => True) enc

structure Given (enc : X → Word) {U V : X → Type}
    (a : ∀ x, Book (U x)) (b : ∀ x, Book (V x)) (m : ∀ x, V x → Row (U x)) : Prop where
  vars : Listable enc a
  rows : Listable enc b
  coeff : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, V (r y)) (i : ∀ y, U (r y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => b (r y)) j →
      Read code (fun y => a (r y)) i → Ints code (fun y => m (r y) (j y) (i y))

namespace Given
variable (h : Given enc a b m)
include h

theorem read {Y : Type} {code : Y → Word} (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Given code (fun y => a (r y)) (fun y => b (r y)) (fun y => m (r y)) :=
  ⟨h.vars.read r hr,h.rows.read r hr,
    fun s j i hs => h.coeff (r ∘ s) j i (hr.read s hs)⟩

theorem indices : Listable enc (fun x => columns (a x) (b x)) :=
  list_union h.vars (list_union h.vars h.rows)

variable [∀ x, DecidableEq (V x)]

theorem entry (j : ∀ x, V x) (i : ∀ x, Columns (U x) (V x)) (hj : Read enc b j)
    (hi : Read enc (fun x => columns (a x) (b x)) i) :
    Ints enc (fun x => augment (m x) (j x) (i x)) := by
  apply Signed.obtain_code
  unfold columns at hi
  apply Book.elim hi
  · intro Y c r v hr hv he
    apply (h.coeff r _ v hr (hj.read r hr) hv).build.congr
    intro y
    rw [he]; rfl
  intro Y c r t hr ht he
  apply Book.elim ht
  · intro Z d s v hs hv hg
    have g := hr.read s hs
    apply (h.coeff (r ∘ s) _ v g (hj.read _ g) hv).neg.build.congr
    intro z
    rw [he,hg]; rfl
  intro Z d s v hs hv hg
  have g := hr.read s hs
  have k := Book.eq hv (hj.read (r ∘ s) g)
  apply (k.signed (.const _ 1) (.const _ 0)).neg.build.congr
  intro z
  rw [he,hg]
  rfl

theorem system_input :
    LP.Provided false (fun _ => True) enc
      (fun x => system (m x) (b x).order (columns (a x) (b x)).order) := by
  refine ⟨h.rows.count,h.indices.count,.const _ 0,?_⟩
  let r := fun x => (b x).entries.length
  let n := fun y : Range r => (columns (a y.1) (b y.1)).entries.length
  let s := fun y : Range n => y.1.1
  have p : Computes (atIndex (atIndex enc r) n) (fun y => enc (s y)) :=
    (Builds.base enc r).atBase n
  have k := h.read s p
  exact k.entry _ _
    (at_slot k.rows (fun y => y.1.2) ((Unary.index enc r).atBase n))
    (at_slot k.indices (fun y => y.2) (Unary.index (atIndex enc r) n))

end Given
end Holant.Channel.Filtration.Poly
