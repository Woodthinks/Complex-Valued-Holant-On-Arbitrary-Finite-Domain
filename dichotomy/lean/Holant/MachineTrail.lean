import Holant.ClassicalQueries

/-!
# Traceback through layers of tentative unary transitions

A composite stores its table and a list of pairs consisting of an
intermediate table and an index into the preceding layer. Reading a
failure chooses one predecessor. The other subcomputations are never
expanded in the trace.
-/

set_option autoImplicit false
namespace Holant.Oracle.Traceback
open Transitions ClassicalSum ClassicalSum.Learning

variable {ι : Type} {D : ι → Type}

abbrev Link (D : ι → Type) := Table D × ℕ
abbrev Cursor (D : ι → Type) := Option ℕ × Row D

structure Trail (D : ι → Type) where
  table : Table D
  back : List (Link D)

def start (f : Table D) : Trail D := ⟨f,[]⟩

def extend (g : Trail D) (f : Link D) : Trail D :=
  ⟨compose f.1 g.table,(g.table,f.2) :: g.back⟩

def jump (test : Row D → Bool) (g : Trail D) (x : Row D) : Cursor D :=
  match g.back.find? (fun z => test (act z.1 x)) with
  | none => (none,x)
  | some z => (some z.2,act z.1 x)

def locate (ds : List (Device D)) (u : Cursor D) : Row D :=
  match u.1.bind (fun k => ds[k]?) with
  | none => u.2
  | some f => f.blame u.2

def reveal (test : Row D → Bool) (ds : List (Device D)) (g : Trail D) : Device D where
  table := g.table
  blame x := locate ds (jump test g x)

theorem reveal_start (test : Row D → Bool) (ds : List (Device D)) (f : Table D) :
    reveal test ds (start f) = Device.basic f := rfl

theorem reveal_extend (test : Row D → Bool) (ds : List (Device D))
    (g : Trail D) (i : Fin ds.length) :
    reveal test ds (extend g ((ds.get i).table,i.val)) =
      (ds.get i).after test (reveal test ds g) := by
  unfold reveal Device.after
  congr 1
  funext x
  simp only [jump,extend,List.find?_cons,Device.run]
  by_cases h : test (act g.table x) = true <;> simp [locate,h,i.isLt]

/-- One entry in the history is shared by all candidates of that level. -/
abbrev Layer (D : ι → Type) := List ι × List (Trail D)
abbrev Bank (D : ι → Type) := List (Layer D)

variable [∀ i, DecidableEq (D i)]
variable (test : Row D → Bool) (p : Pins D)

def devices : Bank D → List (Device D)
  | [] => []
  | (is,ts) :: rest => ts.map (reveal (pinCheck test p is) (devices rest))

def step (u : Cursor D) (layer : Layer D) : Cursor D :=
  match u.1.bind (fun k => layer.2[k]?) with
  | none => (none,u.2)
  | some g => jump (pinCheck test p layer.1) g u.2

theorem locate_cons (u : Cursor D) (layer : Layer D) (rest : Bank D) :
    locate (devices test p (layer :: rest)) u =
      locate (devices test p rest) (step test p u layer) := by
  rcases layer with ⟨is,ts⟩
  rcases u with ⟨_|i,x⟩
  · rfl
  · simp only [devices,step,locate,Option.bind_some,List.getElem?_map]
    cases ts[i]? <;> rfl

theorem traceback (bank : Bank D) (u : Cursor D) :
    (bank.foldl (step test p) u).2 = locate (devices test p bank) u := by
  induction bank generalizing u with
  | nil => rcases u with ⟨_|i,x⟩ <;> simp [locate,devices]
  | cons t ts ih => rw [List.foldl_cons,locate_cons,ih]

def tables : Bank D → List (Table D)
  | [] => []
  | layer :: _ => layer.2.map Trail.table

theorem tables_eq (bank : Bank D) : tables bank = (devices test p bank).map Device.table := by
  cases bank with
  | nil => rfl
  | cons layer rest =>
    cases layer
    rw [tables,devices,List.map_map]
    rfl

end Holant.Oracle.Traceback
