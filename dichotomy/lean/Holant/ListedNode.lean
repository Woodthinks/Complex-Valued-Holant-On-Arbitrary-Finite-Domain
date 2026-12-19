import Holant.ListedFiber

/-! Extracting the lists of axes and local configurations from the actual graph. -/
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

omit [DecidableEq D] [Nonempty D] in
theorem InputData.again (h : InputData enc S) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) : InputData code (fun y => S (r y)) :=
  InputData.read h r hr

omit [Nonempty D] in
theorem InputData.home (h : InputData enc S)
    (hv : Read enc (fun x => (S x).nodes) v)
    {j : ∀ x, ((S x).P (v x)).Occ} (hj : Read enc (fun x => (S x).occurrences (v x)) j) :
    Read enc (fun x => (S x).atlas.blocks)
      (fun x => ((S x).P (v x)).edge (j x)) :=
  Book.join (h.pin id v (fun x => (j x).1) (Builds.identity _) hv (Book.left hj)).1 (Book.right hj)

theorem InputData.flags (h : InputData enc S)
    (hv : Read enc (fun x => (S x).nodes) v) :
    Listable enc (fun x => (S x).vertexFrames (v x)) := by
  obtain ⟨N,k⟩ := h.bound
  have l := h.pos id _ (Builds.identity _) hv
  apply list_functions (list_prod l (list_fixed D _)) (N := N * Fintype.card D)
  · intro x
    have g := Book.length (fun y => (S y).occurrences (v y)) x
    exact g.le.trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ (k x _))
  intro Y c r j hr hj
  have p := h.again r hr
  have m := p.home (hv.read r hr) hj
  exact (p.small m).frames _

theorem InputData.node (h : InputData enc S)
    (hv : Read enc (fun x => (S x).nodes) v) :
    Atlas.Node enc (fun x => (S x).atlas) v := by
  have l := h.pos id _ (Builds.identity _) hv
  refine ⟨list_prod l (list_fixed D _),l,h.labels_list hv,h.flags hv,?_,?_,?_,?_,?_⟩
  · intro Y c r t hr ht
    obtain ⟨N,k⟩ := h.bound
    have g := l.read r hr
    refine list_functions g (N := N) (fun y =>
      (Book.length (fun y => (S (r y)).pos (v (r y))) y).le.trans (k _ _)) ?_
    intro Z d s i hs hi
    let q := r ∘ s
    have m := hr.read s hs
    have a := Book.join hi (Book.lookup (g.read s hs) (ht.read s hs) hi)
    have e := (h.again q m).home (hv.read q m) a
    exact list_fin ((h.again q m).small e).size
  · intro Y c r j hr hj
    have g := h.again r hr
    exact list_fin (g.small (g.home (hv.read r hr) hj)).size
  · exact fun r _ hr hj => (h.again r hr).home (hv.read r hr) hj
  · exact fun r i hr hi => (h.pin r _ i hr (hv.read r hr) hi).2
  intro Y c r t i hr ht hi
  exact Book.join hi (Book.lookup (l.read r hr) ht hi)

theorem InputData.catalog (h : InputData enc S) :
    Atlas.Catalog enc (fun x => (S x).atlas) := by
  refine ⟨h.nodes,list_prod h.wires (list_fixed D _),?_,?_⟩
  · intro Y c r e hr he
    exact ((h.again r hr).small he).tuples _
  exact fun r _ hr hv => (h.again r hr).node hv

end Data
end Holant.Channel.Filtration
