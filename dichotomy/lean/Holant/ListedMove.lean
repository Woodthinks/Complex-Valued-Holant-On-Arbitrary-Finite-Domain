import Holant.ListedState
import Holant.ListedView
import Holant.ListedWeights

/-! A deterministic rational move with the exact path relation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D) (s : LP.Solver)

abbrev splits := ∃ u, d.wins s u
def chosen (h : d.splits s) := d.atlas.marks.firstOf (d.wins s) h

def refineState (u : Program.Mark d.P) : d.State :=
  (fun c => refined (d.label c) (d.height s u c),
    grade d.pin (Many.Local.act d.pin (gauge d.label (d.frames s u)) d.table)
      (d.lifted (d.height s u)))

abbrev prices := Poly.optimalPoint s d.atlas.blocks d.atlas.scalarRows (Program.scalar d.P)
def price (c : d.C) (i : D) := d.prices s (c,d.label c i)
def thin : d.State := (d.label,grade d.pin d.table (d.lifted (d.price s)))

def move : d.State :=
  if h : d.splits s then d.refineState s (d.chosen s h)
  else if Program.Rigid d.P then d.start else d.thin s

omit [Nonempty D] in
theorem refine_step {u : Program.Mark d.P} (hu : d.wins s u) :
    Step d.pin d.label d.table (d.refineState s u).1 (d.refineState s u).2 := by
  obtain ⟨hg,hs,hn,hr⟩ := refine_mark d.pin d.label d.table
    (d.feasible s u) hu (d.frames s u) (d.frames_fit s u hu)
  have he : Physical.read d.label (d.Y s u) (d.frames s u) = d.lifted (d.height s u) :=
    d.height_eq s u hu
  refine ⟨_,_,hg,hr,hs,?_,?_,Or.inl hn⟩
  · change Physical.Refines _ _ (Physical.read d.label (d.Y s u) (d.frames s u))
    rw [he]
    intro c i j
    simp only [refineState,refined_iff,lifted,Rat.cast_inj]
  · change _ = grade _ _ (Physical.read d.label (d.Y s u) (d.frames s u))
    rw [he]
    rfl

omit [Nonempty D] in
theorem thin_step (hn : ¬d.splits s) (hr : ¬Program.Rigid d.P) :
    Step d.pin d.label d.table (d.thin s).1 (d.thin s).2 := by
  have he : ∃ t, 0 < Poly.eval (Program.scalar d.P t) (d.atlas.scalar s) := by
    by_contra! h
    exact hr ((d.atlas.criterion s).mpr
      ⟨fun u g => hn ⟨u,g⟩,fun t => not_lt.mpr (h t)⟩)
  obtain ⟨t,ht⟩ := he
  change 0 < Poly.eval (Program.scalar d.P t) (Poly.lift (d.prices s)) at ht
  rw [Program.eval_scalar] at ht
  split at ht
  · rename_i ha
    have hw : Poly.Feasible (Program.scalar d.P) (Poly.lift (d.prices s)) :=
      (Poly.maximal s d.atlas.blocks d.atlas.scalarRows (Program.scalar d.P)).1
    obtain ⟨safe,hf,sc,hh⟩ := delete d.pin d.label d.table hw ha (neg_pos.mp ht)
    refine ⟨1,_,respects_one _,hh,?_,?_,?_,Or.inr ⟨rfl,rfl,hf⟩⟩
    · rw [act_one]
      exact safe
    · exact fun c i j => ⟨fun h => ⟨h,sc c i j h⟩,And.left⟩
    · rw [act_one]
      rfl
  exact (lt_irrefl _ ht).elim

omit [Nonempty D] in
theorem move_spec : (Terminal d.pin d.label d.table ∧ d.move s = d.start) ∨
    Step d.pin d.label d.table (d.move s).1 (d.move s).2 := by
  unfold move
  split
  · rename_i h
    exact Or.inr (d.refine_step s (d.atlas.marks.first_valid (d.wins s) h))
  rename_i hn
  split
  · rename_i hr
    exact Or.inl ⟨terminal d.pin d.label d.table hr,rfl⟩
  rename_i hr
  exact Or.inr (d.thin_step s hn hr)

end Data
end Holant.Channel.Filtration
