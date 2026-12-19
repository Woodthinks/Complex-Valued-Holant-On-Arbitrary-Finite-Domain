import Holant.MachineScanPageState

/-! Execute a round of the numerical scan. The query order comes from the
numbered incidence list, with label probes before cut probes. The tape
machine selects the first strict proposal and applies only its update. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Encoding
open scoped Classical

variable {X E : Type} {K J : X → Type} [Fintype E]
  {enc : X → Word} {e : Index K} {p : Index J} {d : ℕ}

structure Proposal (J E K : Type) (d : ℕ) where
  enabled : Bool
  atEnd : J
  opposite : J
  output : Page d E K

def Proposal.name (p : Index J) (e : Index K) (x : X) (r : Proposal (J x) E (K x) d) : Word :=
  push (Tape.bit r.enabled) (push (unary (p.slot x r.atEnd).val)
    (push (unary (p.slot x r.opposite).val) (Page.name e x r.output)))

def advance {x : X} (q : J x → Page d E (K x)) (r : List (Proposal (J x) E (K x) d)) :
    J x → Page d E (K x) :=
  (r.find? Proposal.enabled).elim q (fun c => replace q c.atEnd c.opposite c.output)

variable {q : ∀ x, J x → Page d E (K x)} {r : ∀ x, List (Proposal (J x) E (K x) d)}

theorem state_advance (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    (proposals : Tape enc (fun x => Tape.array (Proposal.name p e x)) r) :
    Tape enc (stateName p e) (fun x => advance (q x) (r x)) := by
  have selected := proposals.find (p := fun _ => Proposal.enabled) (by
    intro Y code a t ha ht
    exact Tape.bool (f := fun y => (t y).enabled) ht.build.fst)
  apply selected.elimOption (fun x c => replace (q x) c.atEnd c.opposite c.output) h
  intro Y code a t ha ht
  exact state_replace (p := p.pull a) (e := e.pull a) (h.read a ha) (hp.read a ha)
    ht.build.snd.fst ht.build.snd.snd.fst ht.build.snd.snd.snd

omit [Fintype E] in
theorem advance_idle {x : X} {q : J x → Page d E (K x)} {r : List (Proposal (J x) E (K x) d)}
    (idle : ∀ c ∈ r, c.enabled = false) : advance q r = q := by
  have empty : r.find? Proposal.enabled = none := by
    induction r with
    | nil => rfl
    | cons head tail ih =>
      rw [List.find?_cons, idle head (by simp)]
      exact ih (fun c hc => idle c (List.mem_cons_of_mem _ hc))
  simp only [advance,empty,Option.elim_none]

variable (propose : ∀ x, (J x → Page d E (K x)) → List (Proposal (J x) E (K x) d))

def iterate (q : ∀ x, J x → Page d E (K x)) (x : X) (k : ℕ) : J x → Page d E (K x) :=
  (fun t => advance t (propose x t))^[k] (q x)

/-- Materialize the global page table after every round. The numerical
probe generator reads the current table on its input tape. -/
theorem state_iterate (h : Tape enc (stateName p e) q) (hp : p.Clock false (fun _ => True) enc)
    {n m : X → ℕ} (clock : Counts enc n) (space : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x k, k ≤ n x → (stateName p e x (iterate propose q x k)).length ≤ m x)
    (probes : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (s : ∀ y, J (a y) → Page d E (K (a y))),
      Computes code (fun y => enc (a y)) →
      Tape code (fun y => stateName p e (a y)) s →
      Tape code (fun y => Tape.array (Proposal.name p e (a y))) (fun y => propose (a y) (s y))) :
    Tape enc (stateName p e) (fun x => iterate propose q x (n x)) := by
  refine Tape.scan (iterate propose q) clock h ?_ space size
  intro Y code a k hk ha hk' ht
  refine (state_advance (p := p.pull a) (e := e.pull a) ht (hp.read a ha) (probes a _ ha ht)).cong ?_
  intro y
  exact (Function.iterate_succ_apply' (fun t => advance t (propose (a y) t)) (k y) (q (a y))).symm

end Holant.Oracle.Chart.Transfer.Page
