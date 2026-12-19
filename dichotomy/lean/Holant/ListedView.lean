import Holant.ChannelFlagStep
import Holant.ListedSlopes

/-! Reading one incidence of every block, including self-loops and empty fibres. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D) (s : LP.Solver) (u : Program.Mark d.P)

def atPort (c : d.C) := d.pin.symm (c,false)
def incident (e : d.C × D) : Σ v, (d.P v).Occ :=
  ⟨(d.atPort e.1).1,(d.atPort e.1).2,e.2⟩

omit [Nonempty D] in
theorem incident_eq (e : d.C × D) :
    (d.P (d.incident e).1).edge (d.incident e).2 = e := by
  have k := congrArg Prod.fst (d.pin.apply_symm_apply (e.1,false))
  exact Prod.ext k rfl

abbrev View (e : d.C × D) := Law.Axis d.K (Family d.K d.label e) × (Fin (d.dim e) → ℚ)

def portView (v : d.W) (j : (d.P v).Occ) (e : d.C × D) (h : (d.P v).edge j = e) :
    d.View e :=
  h ▸ (show d.View ((d.P v).edge j) from ((d.pick s u v j).1,d.levelAt s u v j))

def view (e : d.C × D) := d.portView s u (d.incident e).1 (d.incident e).2 e (d.incident_eq e)

omit [Nonempty D] in
theorem portView_spec (hu : d.wins s u) (v : d.W) (j : (d.P v).Occ) (e : d.C × D)
    (h : (d.P v).edge j = e) :
    Sorted (d.Y s u e) (d.portView s u v j e h).1 ∧
    ∀ i, (d.Y s u e).ht ((d.portView s u v j e h).1 i) = (d.portView s u v j e h).2 i := by
  subst e
  exact d.pick_spec s u v j hu

def frames : Frames d.K (Family d.K d.label) := fun e => (d.view s u e).1
def height (c : d.C) (i : D) : ℚ :=
  let z := Fiber.number d.K (d.label c) i
  (d.view s u (c,z.1)).2 z.2

omit [Nonempty D] in
theorem frames_fit (hu : d.wins s u) : Fits (d.Y s u) (d.frames s u) :=
  fun e => (d.portView_spec s u hu _ _ e (d.incident_eq e)).1.1

omit [Nonempty D] in
theorem height_eq (hu : d.wins s u) :
    Physical.read d.label (d.Y s u) (d.frames s u) = (fun c i => (d.height s u c i : ℝ)) := by
  funext c i
  let e := (c,(Fiber.number d.K (d.label c) i).1)
  exact (d.portView_spec s u hu _ _ e (d.incident_eq e)).2 _

end Data
end Holant.Channel.Filtration
