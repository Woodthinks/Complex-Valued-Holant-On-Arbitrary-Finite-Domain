import Holant.ListedView

/-! Reading inverse incidences and coordinates of a block. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable {u : ∀ x, Program.Mark (S x).P} {c : ∀ x, (S x).C} {a : X → D}
  (s : LP.Solver) (h : InputData enc S)
  (hu : Read enc (fun x => (S x).atlas.marks) u)
include h

omit [DecidableEq D] [Nonempty D] in
theorem InputData.port (hc : Read enc (fun x => (S x).wires) c) :
    Read enc (fun x => Book.sigma (S x).nodes (S x).pos) (fun x => (S x).atPort (c x)) := by
  apply Book.determine (list_sigma h.nodes h.pos)
  intro Y code r z hr hz
  obtain ⟨he,hd⟩ := h.pin r _ _ hr (Book.first hz) (Book.second hz)
  apply ((Book.eq he (hc.read r hr)).and (hd.map (· = false))).iff
  intro y
  rw [atPort, Equiv.eq_symm_apply]
  rw [Prod.ext_iff]
  rfl

theorem InputData.number (hc : Read enc (fun x => (S x).wires) c) (ha : Tests enc a) :
    let t := fun x => Fiber.number (S x).K ((S x).label (c x)) (a x)
    Tests enc (fun x => (t x).1) ∧ Counts enc (fun x => (t x).2.val) := by
  intro t
  have ha' : Tests enc (fun x => (t x).1) := (h.labels id c (.identity _) hc).map₂ ha (fun f i => f i)
  have he := Book.join hc (Book.fixed_read ha')
  refine ⟨ha',?_⟩
  change Read enc (fun x => fin ((S x).dim (c x,(t x).1))) (fun x => (t x).2)
  apply Book.determine (list_fin (h.small he).size)
  intro Y code r i hr hi
  have k := (h.again r hr).coord (he.read r hr) (j := i) hi
  apply (k.eq (ha.read r hr)).iff
  intro y
  let p := (S (r y)).label (c (r y))
  let K := (S (r y)).K
  have g := Fiber.inj K p (t (r y)).1
  exact (congrArg (fun x => Fiber.coord K p (t (r y)).1 (i y) = x)
    ((Fiber.number K p).symm_apply_apply (a (r y))).symm).to_iff.trans g.eq_iff

end Data
end Holant.Channel.Filtration
