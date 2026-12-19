import Holant.MachineScanSweep
import Holant.MachineTables

/-! Numerical label and cut probes become executable page proposals.
The only matrix supplied by a local probe is its recovered copy or
exchange tensor. The command derives its strictness from the old page. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Matrix Encoding
open scoped Classical

variable {X E : Type} {K J : X → Type} [Fintype E] [∀ x, Field (K x)]
  {enc : X → Word} {e : Index K} {p : Index J} {d : ℕ}
  {u v : ∀ x, J x} {q : ∀ x, Page d E (K x)} {M : ∀ x, Copy E (K x)}

omit [∀ x, Field (K x)] in
theorem Proposal.encode (r : ∀ x, Proposal (J x) E (K x) d)
    (enabled : Tests enc (fun x => (r x).enabled))
    (origin : p.Item false (fun _ => True) enc (fun x => (r x).atEnd))
    (opposite : p.Item false (fun _ => True) enc (fun x => (r x).opposite))
    (output : Tape enc (Page.name e) (fun x => (r x).output)) :
    Tape enc (Proposal.name p e) r :=
  (Tape.of_bool enabled).build.field (origin.ordinal.field (opposite.ordinal.field output.build))

def labelProposal (q : ∀ x, Page d E (K x)) (u v : ∀ x, J x) (M : ∀ x, Copy E (K x)) (x : X) :
    Proposal (J x) E (K x) d := ⟨decide ((q x).copy ≠ M x),u x,v x,whole (M x)⟩

omit [∀ x, Field (K x)] in
theorem write_labelProposal (h : Tape enc (Page.name e) q) (m : MatRead enc e M)
    (hu : p.Item false (fun _ => True) enc u) (hv : p.Item false (fun _ => True) enc v) :
    Tape enc (Proposal.name p e) (labelProposal q u v M) :=
  Proposal.encode _ (((read_copy h).eq m).not.decide) hu hv (write_whole m)

def cutProposal (q : ∀ x, Page d E (K x)) (u v : ∀ x, J x)
    (k : X → Fin d) (M : ∀ x, Copy E (K x)) (x : X) : Proposal (J x) E (K x) d :=
  let C := (q x).copy
  let T := M x
  let splitLabels := C ≠ T * T
  ⟨decide ((k x).val < (q x).count ∧ (splitLabels ∨ signal C ((q x).cell (k x)) T ≠ 0)),
    u x,v x, if splitLabels then whole (T * T) else (q x).split (k x) T⟩

theorem write_cutProposal (h : Tape enc (Page.name e) q) (m : MatRead enc e M)
    (hu : p.Item false (fun _ => True) enc u) (hv : p.Item false (fun _ => True) enc v)
    (ops : e.RingOps false (fun _ => True) enc) {k : X → Fin d}
    (hk : Counts enc (fun x => (k x).val)) : Tape enc (Proposal.name p e) (cutProposal q u v k M) := by
  have copy := read_copy h
  have slot := read_cell h hk
  have square := MatRead.mul ops m m
  have growth := (copy.eq square).not
  have traceRead {F : ∀ x, Copy E (K x)} (r : MatRead enc e F) :
      e.Item false (fun _ => True) enc (fun x => Matrix.trace (F x)) :=
    ops.sum_fixed (fun i => r i i)
  have sig : e.Item false (fun _ => True) enc (fun x => signal ((q x).copy) ((q x).cell (k x)) (M x)) :=
    ops.add (ops.sub (ops.sub (traceRead copy) (traceRead m)) (traceRead (MatRead.mul ops m slot))) (traceRead slot)
  have enabled := ((hk.lt (read_count h)).and (growth.or (sig.eq ops.zero).not)).decide
  have out := Tape.choose growth (write_whole (d := d) square) (write_split h ops hk m)
  exact Proposal.encode _ enabled hu hv out

end Holant.Oracle.Chart.Transfer.Page
