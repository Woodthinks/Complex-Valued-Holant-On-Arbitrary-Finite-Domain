import Holant.MachineTerminalVisitLabels
import Holant.MachineTerminalPortVisit

/-! A route query carries the original input, both formal endpoints,
and the independently selected sector at each port of the vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalAlphabet
open Oracle Oracle.Book Oracle.Tour Oracle.Transfer
open scoped Classical

variable {X D : Type} [Fintype D] {S : X → Data D} {a b : ℕ} {enc : X → Word}

structure VisitRequest (S : X → Data D) (a b : ℕ) where
  origin : X
  start : End ((S origin).formalSize a)
  finish : End ((S origin).formalSize a)
  labels : (S origin).I (((S origin).formalIncidence start).1) → Fin b

def visitRequestBook (x : X) (s : End ((S x).formalSize a)) :=
  Book.functions ((S x).pos (((S x).formalIncidence s).1)) (fun _ => Book.fin b)

def visitRequestCode (enc : X → Word) (q : VisitRequest S a b) : Word :=
  Encoding.push (Encoding.push (Encoding.push (enc q.origin) (endCode q.start)) (endCode q.finish))
    ((visitRequestBook (b := b) q.origin q.start).name q.labels)

omit [Fintype D] in
theorem visitRequest_origin :
    Computes (visitRequestCode (S := S) (a := a) (b := b) enc) (fun q => enc q.origin) :=
  (Builds.first _ _).fst.fst

omit [Fintype D] in
theorem visitRequest_start :
    Tape (visitRequestCode (S := S) (a := a) (b := b) enc) (fun _ => endCode) VisitRequest.start :=
  (Builds.first _ _).fst.snd

omit [Fintype D] in
theorem visitRequest_finish :
    Tape (visitRequestCode (S := S) (a := a) (b := b) enc) (fun _ => endCode) VisitRequest.finish :=
  (Builds.first _ _).snd

omit [Fintype D] in
theorem visitRequest_labels :
    Read (visitRequestCode (S := S) (a := a) (b := b) enc)
      (fun q => visitRequestBook (b := b) q.origin q.start) VisitRequest.labels :=
  Builds.second _ _

/-- Re-encode the unary sector numbers for APIs using fixed finite
books; the underlying request labels remain unchanged. -/
theorem visitRequest_fixed_labels [NeZero b] (data : Data.InputData enc S) :
    Read (visitRequestCode (S := S) (a := a) (b := b) enc)
      (fun q => functions ((S q.origin).pos (((S q.origin).formalIncidence q.start).1))
        (fun _ => Book.fixed (Fin b))) VisitRequest.labels := by
  let _ : Nonempty (Fin b) := ⟨⟨0,NeZero.pos b⟩⟩
  let r := fun q : VisitRequest S a b => q.origin
  let v := fun q : VisitRequest S a b => ((S q.origin).formalIncidence q.start).1
  have node := Book.first (((data.read r visitRequest_origin).formal_end visitRequest_start).1)
  have ports := (data.read r visitRequest_origin).pos id v (.identity _) node
  apply Book.tabulate ports
  intro Y code q i hq hi
  have names : Tape code (fun _ => Tape.number) (fun y => (q y).labels (i y)) :=
    Book.lookup (ports.read q hq) (visitRequest_labels.read q hq) hi
  exact Book.fixed_read (Known.finite (fun j => names.eq (Builds.const _ (Tape.number j))
    (fun _ => Tape.number_unique)))

omit [Fintype D] in
theorem visitRequest_call {Y : Type} {code : Y → Word} (r : Y → X)
    (u v : ∀ y,End ((S (r y)).formalSize a))
    (q : ∀ y,(S (r y)).I (((S (r y)).formalIncidence (u y)).1) → Fin b)
    (hr : Computes code (fun y => enc (r y)))
    (hu : Tape code (fun _ => endCode) u) (hv : Tape code (fun _ => endCode) v)
    (hq : Read code (fun y => visitRequestBook (b := b) (r y) (u y)) q) :
    Computes code (fun y => visitRequestCode enc ⟨r y,u y,v y,q y⟩) :=
  ((hr.field hu).field hv).field hq

omit [Fintype D] in
/-- Any single tape program on these queries serves every local call
made by the production route compiler. -/
theorem visitRequest_replay {K : X → Type} {e : Oracle.Index K} {d : ℕ}
    (visit : ∀ q : VisitRequest S a b,Option (Oracle.Transfer.Key b d (K q.origin)))
    (read : Tape (visitRequestCode (S := S) (a := a) (b := b) enc)
      (fun q => Tape.opt (keyCode (e.scalar q.origin))) visit)
    {Y : Type} {code : Y → Word} (r : Y → X)
    (u v : ∀ y,End ((S (r y)).formalSize a))
    (q : ∀ y,(S (r y)).I (((S (r y)).formalIncidence (u y)).1) → Fin b)
    (hr : Computes code (fun y => enc (r y)))
    (hu : Tape code (fun _ => endCode) u) (hv : Tape code (fun _ => endCode) v)
    (hq : Read code (fun y => visitRequestBook (b := b) (r y) (u y)) q) :
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y)))) (fun y => visit ⟨r y,u y,v y,q y⟩) :=
  read.read (fun y => ⟨r y,u y,v y,q y⟩) (visitRequest_call r u v q hr hu hv hq)

end Holant.Channel.Filtration.Data.TerminalAlphabet
