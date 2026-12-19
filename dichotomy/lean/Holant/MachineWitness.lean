import Holant.MachineSolver

/-! Reading compact witness rows and obtaining a provisional table for
each fork key of a relation. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {q : ∀ x, Search (S x).D} {u : ∀ x, Row (S x).D}
variable {k : ∀ x, Key (S x).D} {l : ∀ x, List (Row (S x).D)}

theorem Tape.unbox {A : X → Type} {a : ∀ x, A x → Word} {v : ∀ x, Except Empty (A x)}
    (h : Tape enc (fun x => err Empty.elim (a x)) v) :
    Tape enc a (fun x => Learning.unbox (v x)) := by
  apply h.splitExcept
  · intro Y code r t _ _ _
    exact (Builds.const _ []).congr (fun y => (t y).elim)
  · intro Y code r t _ ht he
    exact ht.cong (fun y => by rw [he]; rfl)

variable (g : Catalogued enc S d) (h : Searchable enc S q)
include g

include h in
theorem Searchable.fork (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => Tape.opt (S x).witness) (fun x => Learning.findFork (S x).L (q x) (k x)) :=
  ((h.asOracle g).fork g (g.before hk.index) hk.index hk.source hk.target).unbox

include h in
theorem Searchable.witness :
    Tape enc (fun x => Tape.array (S x).row) (fun x => Learning.witness (S x).L (q x)) := by
  unfold Learning.witness
  apply (h id _ (.identity _) g.emptyPins).toList.append
  apply g.keys.flatMap
  intro Y code r w hr hw
  have a : Searchable code (fun y => S (r y)) (fun y => q (r y)) := h.read r hr
  apply (a.fork (g.read r hr) hw).splitOption
  · intro Z src t _ he
    simp only [he,Learning.rowsOf]
    exact Tape.nil _ _
  · intro Z src t v ht hv he
    simp only [he,Learning.rowsOf]
    exact hv.first.cons hv.second.singleton

theorem Catalogued.movePins (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => (S x).entries.pins) (fun x => Learning.movePins (S x).L.order (k x)) := by
  have a : Tape enc (fun x => (S x).entries.subset)
      (fun x => Finset.univ.filter (fun p : Sigma (S x).D =>
        ((S x).L.order p.1).val < ((S x).L.order (k x).1).val)) := by
    apply g.entries.subset
    intro Y code r p hr hp
    have b := g.read r hr
    exact ((b.place hp.base).lt ((g.place hk.index).read _ hr)).iff
      (fun _ => ⟨fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
        fun a => (Finset.mem_filter.mp a).2⟩)
  exact g.entries.prescribe (g.entries.onSet a g.identity) (hk.index.entry hk.source) hk.target.some

theorem Catalogued.proposals {t : ∀ x, Search (Entry (S x).D)}
    (ht : Searchable enc (fun x => (S x).entries) t) :
    Tape enc (fun x => Tape.array (S x).table) (fun x => Learning.proposals (S x).L (t x)) := by
  apply g.keys.filterMap
  intro Y code r w hr hw
  exact ht r _ hr ((g.read r hr).movePins hw)

include h in
theorem Searchable.sampleQuery (m : ℕ) (hu : Tape enc (fun x => (S x).row) u)
    (hl : Tape enc (fun x => Tape.array (S x).row) l) :
    Searchable enc (fun x => (S x).entries)
      (fun x => Learning.sampleQuery (S x).L m (q x) (u x) (l x)) := by
  let Q := fun x i =>
    Learning.cylinder (Learning.full (S x).L) (Learning.sample (l x) (u x) i)
      (Learning.asOracle (q x))
  have a : Family enc (fun x => (S x).entries) (fun _ => (Empty.elim : Empty → Word)) Q := by
    intro Y code r i hr hi
    exact ((h.asOracle g).read r hr).cylinder (g.read r hr) (g.full.read _ hr)
      (((hu.sample hl).read r hr).sectionGet (i := i) hi)
  intro Y code r p hr hp
  exact (Programmable.solve m (e := fun _ => (Empty.elim : Empty → Word))
    Q g.entries hl.count @a).extract r p hr hp

end Holant.Oracle
