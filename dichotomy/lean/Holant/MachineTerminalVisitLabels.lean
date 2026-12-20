import Holant.MachineTerminalPortNativeProbe
import Holant.ResidueTerminalRouteTables
import Holant.MachineFibrePhysicalLayout

/-! Decode the two independently selected port labels for a candidate
route visit. The second endpoint is read after reversing the wire. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {D : Type} [Fintype D] {a b : ℕ} [NeZero b] (s : Data D)

def visitOwner (u : FormalEnd s a) : s.W := (s.formalIncidence u).1

def visitPort (u : FormalEnd s a) : s.I (s.visitOwner u) := (s.formalIncidence u).2

def visitExit (u v : FormalEnd s a) (same : s.visitOwner (formalFlip v) = s.visitOwner u) :
    s.I (s.visitOwner u) :=
  same ▸ s.visitPort (formalFlip v)

def visitLabel (u : FormalEnd s a) (q : s.I (s.visitOwner u) → Fin b) : Fin b := q (s.visitPort u)

def visitExitLabel (u v : FormalEnd s a) (q : s.I (s.visitOwner u) → Fin b) : Fin b :=
  if same : s.visitOwner (formalFlip v) = s.visitOwner u then q (s.visitExit u v same)
  else ⟨0,NeZero.pos b⟩

omit [Fintype D] in
private theorem visitPort_name {v w : s.W} (h : v = w) (i : s.I v) :
    (s.pos v).name i = (s.pos w).name (h ▸ i) := by
  cases h
  rfl

variable {X : Type} {enc : X → Word} {S : X → Data D} (data : InputData enc S)
  {u v : ∀ x,FormalEnd (S x) a}
  (hu : Tape enc (fun _ => endCode) u) (hv : Tape enc (fun _ => endCode) v)
  {q : ∀ x,(S x).I ((S x).visitOwner (u x)) → Fin b}
  (hq : Read enc (fun x => functions ((S x).pos ((S x).visitOwner (u x)))
    (fun _ => Book.fixed (Fin b))) q)

include data hu hq in
theorem InputData.read_visit_label :
    Tape enc (fun _ => Tape.number) (fun x => (S x).visitLabel (u x) (q x)) := by
  have incidence := (data.formal_end hu).1
  have owner := Book.first incidence
  have port := Book.second incidence
  have pos := data.pos id (fun x => (S x).visitOwner (u x)) (.identity _) owner
  have out := Book.lookup pos hq port
  exact (Book.known out).number Fin.val

include data hu hv hq in
theorem InputData.read_visit_exit_label :
    Tape enc (fun _ => Tape.number) (fun x => (S x).visitExitLabel (u x) (v x) (q x)) := by
  let flip : ∀ x,FormalEnd (S x) a := fun x => formalFlip (v x)
  have flipRead : Tape enc (fun _ => endCode) flip :=
    hv.fst.of_pair (Tape.of_bool (hv.snd.bool.map Bool.not))
  have left := (data.formal_end hu).1
  have right := (data.formal_end flipRead).1
  have same := Book.eq (Book.first right) (Book.first left)
  apply Tape.cases (fun x => (S x).visitOwner (flip x) = (S x).visitOwner (u x)) same
  · let r : {x // (S x).visitOwner (flip x) = (S x).visitOwner (u x)} → X := Subtype.val
    have pos := data.pos r (fun y => (S (r y)).visitOwner (u (r y))) (.identity _) ((Book.first left).read r (.identity _))
    have port : Read (fun y => enc (r y)) (fun y => (S (r y)).pos ((S (r y)).visitOwner (u (r y))))
        (fun y => (S (r y)).visitExit (u (r y)) (v (r y)) y.property) := by
      have original := (Book.second right).read r (.identity _)
      exact original.cast (fun y => (S (r y)).visitPort_name y.property _)
    have out := Book.lookup pos (hq.read r (.identity _)) port
    have read : Tape (fun y => enc (r y)) (fun _ => Tape.number)
        (fun y => q (r y) ((S (r y)).visitExit (u (r y)) (v (r y)) y.property)) :=
      (Book.known out).number Fin.val
    exact read.cong (fun y => by rw [visitExitLabel,dite_eq_left y.property])
  · have read : Tape _ (fun _ => Tape.number) (fun _ => (⟨0,NeZero.pos b⟩ : Fin b)) :=
      Unary.const (fun y : {x // (S x).visitOwner (flip x) ≠ (S x).visitOwner (u x)} =>
        enc y.val) 0
    exact read.cong (fun y => by rw [visitExitLabel,dite_eq_right y.property])

end Holant.Channel.Filtration.Data
