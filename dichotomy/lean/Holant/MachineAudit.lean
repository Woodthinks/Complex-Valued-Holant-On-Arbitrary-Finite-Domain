import Holant.MachineTrail

/-! Projecting the audited sweep onto finite tables with predecessor indices. -/

set_option autoImplicit false
namespace Holant.Oracle.Traceback
open Transitions ClassicalSum ClassicalSum.Learning

variable {ι C : Type} {D : ι → Type} [Fintype ι]
variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (o : OrderOf ι)

def tags (l : List (Table D)) : List (Link D) :=
  List.ofFn (fun i : Fin l.length => (l.get i,i.val))

omit [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem tags_eq (ds : List (Device D)) :
    tags (ds.map Device.table) =
      (List.finRange ds.length).map (fun i => ((ds.get i).table,i.val)) := by
  apply List.ext_getElem (by simp [tags])
  intro i hi hj
  simp [tags]

def extendAll (tables : List (Table D)) (k : ℕ) (gs : List (Trail D)) :=
  gs.flatMap fun g =>
    ((tags tables).filter (fun f => decide (FixedBefore o k f.1))).map (extend g)

theorem extend_exact (p : Proposals D) (test : Row D → Bool) (k : ℕ) (gs : List (Trail D)) :
    (extendAll o (p.devices.map Device.table) k gs).map (reveal test p.devices) =
      expand o test p k (gs.map (reveal test p.devices)) := by
  unfold extendAll expand
  rw [List.map_flatMap,List.flatMap_map]
  apply congrArg (fun f => gs.flatMap f)
  funext g
  rw [tags_eq,List.filter_map,List.map_map,List.map_map]
  have print : p.devices = (List.finRange p.devices.length).map p.devices.get := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  conv_rhs =>
    enter [2,2]
    rw [print]
  rw [List.filter_map,List.map_map]
  apply congrArg (fun f => List.map f _)
  funext i
  exact reveal_extend _ _ _ _

theorem retain_map {A B : Type} [DecidableEq C] (f : A → B) (color : B → C) (l : List A) :
    (retain (color ∘ f) l).map f = retain color (l.map f) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,retain,retain,← ih,List.map_map]
    dsimp only [Function.comp_apply]
    split <;> rfl

variable [DecidableEq C]
variable (u : Row D) (r : ℕ) (color : Row D → C) (test : Row D → Bool) (c : Proposals D)

def explore : ℕ → Except (Row D) (List (Trail D))
  | 0 => .ok [start (identity D)]
  | k+1 =>
    if r ≤ k then
      (explore k).bind fun gs =>
        let ts := extendAll o (c.devices.map Device.table) k gs
        match ts.find? (fun f => !(test (act f.table u))) with
        | some f => .error ((reveal test c.devices f).blame u)
        | none => .ok (retain (fun f => color (act f.table u)) ts)
    else .ok [start (identity D)]

theorem explore_exact (n : ℕ) :
    (explore o u r color test c n).map (List.map (reveal test c.devices)) =
      Learning.sweep o u r color test c n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [explore,Learning.sweep]
    split
    · rw [← ih]
      cases explore o u r color test c k with
      | error _ => rfl
      | ok gs =>
        simp only [Except.map,Except.bind,← extend_exact,inspect,List.find?_map]
        generalize extendAll o (c.devices.map Device.table) k gs = ts
        change Except.map _ (match ts.find? (fun f => !(test (act f.table u))) with
          | some f => Except.error ((reveal test c.devices f).blame u)
          | none => Except.ok (retain (fun f => color (act f.table u)) ts)) = _
        rw [show ((fun f : Device D => !(test (f.run u))) ∘ reveal test c.devices) =
            (fun f => !(test (act f.table u))) from rfl]
        cases h : ts.find? (fun f => !(test (act f.table u))) with
        | some f => rfl
        | none =>
          exact congrArg Except.ok (retain_map (reveal test c.devices) (fun g => color (g.run u)) ts)
    · rfl

end Holant.Oracle.Traceback
