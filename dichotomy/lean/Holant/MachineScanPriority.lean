import Holant.MachineScanSweep

/-! Label growth takes priority over cuts. The cut generator is issued only
on pages at which the entire label scan returned no strict probe. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open scoped Classical

variable {X E : Type} {K J : X → Type} [Fintype E]
  {enc : X → Word} {e : Index K} {p : Index J} {d : ℕ}
  {q : ∀ x, J x → Page d E (K x)}
  {labels cuts : ∀ x, List (Proposal (J x) E (K x) d)}

def priorityAdvance {x : X} (q : J x → Page d E (K x))
    (labels cuts : List (Proposal (J x) E (K x) d)) : J x → Page d E (K x) :=
  (labels.find? Proposal.enabled).elim (advance q cuts)
    (fun c => replace q c.atEnd c.opposite c.output)

/-- Only the first unsuccessful label sweep exposes the cut program. Thus
the local cut generator can assume that the numerical pages are full. -/
theorem state_priority (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    (label : Tape enc (fun x => Tape.array (Proposal.name p e x)) labels)
    (cut : ∀ {Y : Type} {code : Y → Word} (a : Y → X),
      Computes code (fun y => enc (a y)) → (∀ y, (labels (a y)).find? Proposal.enabled = none) →
      Tape code (fun y => Tape.array (Proposal.name p e (a y))) (fun y => cuts (a y))) :
    Tape enc (stateName p e) (fun x => priorityAdvance (q x) (labels x) (cuts x)) := by
  have selected := label.find (p := fun _ => Proposal.enabled) (by
    intro Y code a t ha ht
    exact Tape.bool (f := fun y => (t y).enabled) ht.build.fst)
  apply selected.splitOption
  · intro Y code a ha hn
    refine (state_advance (p := p.pull a) (e := e.pull a) (h.read a ha) (hp.read a ha) (cut a ha hn)).cong ?_
    intro y
    simp only [priorityAdvance,hn y,Option.elim_none]
    rfl
  · intro Y code a c ha hc hs
    refine (state_replace (p := p.pull a) (e := e.pull a) (h.read a ha) (hp.read a ha)
      hc.build.snd.fst hc.build.snd.snd.fst hc.build.snd.snd.snd).cong ?_
    intro y
    simp only [priorityAdvance,hs y,Option.elim_some]
    rfl

abbrev PageTable (J E K : Type) (d : ℕ) := J → Page d E K

variable (labelBatch cutBatch : ∀ x, PageTable (J x) E (K x) d → List (Proposal (J x) E (K x) d))

def priorityIterate (q : ∀ x, PageTable (J x) E (K x) d) (x : X) (k : ℕ) : PageTable (J x) E (K x) d :=
  (fun t => priorityAdvance t (labelBatch x t) (cutBatch x t))^[k] (q x)

theorem state_priority_iterate_on_path (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    (he : e.Clock false (fun _ => True) enc) {n : X → ℕ} (clock : Counts enc n)
    (capacity : ∀ x k, k ≤ n x → ∀ i, (priorityIterate labelBatch cutBatch q x k i).count ≤ d)
    (label : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (k : Y → ℕ), (∀ y,k y < n (a y)) →
      Computes code (fun y => enc (a y)) → Counts code k →
      Tape code (fun y => stateName p e (a y)) (fun y => priorityIterate labelBatch cutBatch q (a y) (k y)) →
      Tape code (fun y => Tape.array (Proposal.name p e (a y)))
        (fun y => labelBatch (a y) (priorityIterate labelBatch cutBatch q (a y) (k y))))
    (cut : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (k : Y → ℕ), (∀ y,k y < n (a y)) →
      Computes code (fun y => enc (a y)) → Counts code k →
      Tape code (fun y => stateName p e (a y)) (fun y => priorityIterate labelBatch cutBatch q (a y) (k y)) →
      (∀ y, (labelBatch (a y) (priorityIterate labelBatch cutBatch q (a y) (k y))).find?
        Proposal.enabled = none) →
      Tape code (fun y => Tape.array (Proposal.name p e (a y)))
        (fun y => cutBatch (a y) (priorityIterate labelBatch cutBatch q (a y) (k y)))) :
    Tape enc (stateName p e) (fun x => priorityIterate labelBatch cutBatch q x (n x)) := by
  let c (m : ℕ) := PolyCost.const (fun x => (enc x).length) m
  have localSpace : PolyCost (fun x => (enc x).length) (fun x => space E d (e.length x)) :=
    (c (4*d+2)).add ((c (d+1)).mul ((c 2).mul ((c (Fintype.card (PairIndex E))).mul
      (((c 2).mul he.size).add (c 1))) |>.add (c 1)))
  have globalSpace := hp.size.mul (((c 2).mul localSpace).add (c 1))
  refine Tape.scan (priorityIterate labelBatch cutBatch q) clock h ?_ globalSpace
    (fun x k hk => state_bound p e x _ (capacity x k hk))
  intro Y code a k hk ha hi ht
  refine (state_priority (p := p.pull a) (e := e.pull a)
    (cuts := fun y => cutBatch (a y) (priorityIterate labelBatch cutBatch q (a y) (k y))) ht (hp.read a ha)
    (label a k hk ha hi ht) ?_).cong ?_
  · intro Z src r hr none
    exact cut (a ∘ r) (k ∘ r) (fun z => hk (r z)) (ha.read _ hr) (hi.read _ hr) (ht.read _ hr) none
  · intro y
    exact (Function.iterate_succ_apply' (fun t => priorityAdvance t (labelBatch (a y) t) (cutBatch (a y) t))
      (k y) (q (a y))).symm

theorem state_priority_iterate (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    (he : e.Clock false (fun _ => True) enc) {n : X → ℕ} (clock : Counts enc n)
    (capacity : ∀ x k, k ≤ n x → ∀ i, (priorityIterate labelBatch cutBatch q x k i).count ≤ d)
    (label : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (s : ∀ y, PageTable (J (a y)) E (K (a y)) d),
      Computes code (fun y => enc (a y)) → Tape code (fun y => stateName p e (a y)) s →
      Tape code (fun y => Tape.array (Proposal.name p e (a y))) (fun y => labelBatch (a y) (s y)))
    (cut : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (s : ∀ y, PageTable (J (a y)) E (K (a y)) d),
      Computes code (fun y => enc (a y)) → Tape code (fun y => stateName p e (a y)) s →
      (∀ y, (labelBatch (a y) (s y)).find? Proposal.enabled = none) →
      Tape code (fun y => Tape.array (Proposal.name p e (a y))) (fun y => cutBatch (a y) (s y))) :
    Tape enc (stateName p e) (fun x => priorityIterate labelBatch cutBatch q x (n x)) :=
  state_priority_iterate_on_path labelBatch cutBatch h hp he clock capacity
    (fun a _ _ ha _ hs => label a _ ha hs) (fun a _ _ ha _ hs => cut a _ ha hs)

end Holant.Oracle.Chart.Transfer.Page
