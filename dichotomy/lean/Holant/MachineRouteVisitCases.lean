import Holant.MachineRouteTerminalTables
import Holant.MachineRouteJointSlotVisits

/-! Compile pure, product and absent visits into one input-driven tape.
The selected pure visit is computed only on its live query stratum. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x,Field (K x)]
  {e : Index K} {b d : ℕ} [NeZero d]
  (ops : e.RingOps false (fun _ => True) enc)
  {active pure : X → Prop} [∀ x,Decidable (active x)] [∀ x,Decidable (pure x)]
  {source target : X → Fin b} {P Q : ∀ x,Matrix (Fin d) (Fin d) (K x)}

abbrev PureCase := {x // active x ∧ pure x}

def compiledVisit
    (selected : ∀ y : PureCase (active := active) (pure := pure),Key b d (K y.val)) (x : X) :
    Option (Key b d (K x)) :=
  if h : active x ∧ pure x then some (selected ⟨x,h⟩)
  else if active x then some (source x,target x,ClassicalSum.Cycle.Transition.Z (P x) (Q x))
  else none

include ops in
theorem compiledVisit_read (ha : Tests enc active) (hp : Tests enc pure)
    (hs : Tape enc (fun _ => Tape.number) source) (ht : Tape enc (fun _ => Tape.number) target)
    (p : MatRead enc e P) (q : MatRead enc e Q)
    (selected : ∀ y : PureCase (active := active) (pure := pure),Key b d (K y.val))
    (selectedRead : Keys (fun y : PureCase (active := active) (pure := pure) => enc y.val)
      (e.pull Subtype.val) selected) :
    Tape enc (fun x => Tape.opt (keyCode (e.scalar x)))
      (compiledVisit (active := active) (pure := pure) (source := source) (target := target)
        (P := P) (Q := Q) selected) := by
  have caseTest := ha.and hp
  apply Tape.cases _ caseTest
  · exact selectedRead.some.cong (fun y => by simp [compiledVisit,y.property])
  · let r := fun y : {x // ¬(active x ∧ pure x)} => y.val
    have test := ha.read r (.identity _)
    let g := ops.read r (.identity _)
    let row := key_tape (hs.read r (.identity _)) (ht.read r (.identity _))
      (product_box_read g (p.read r (.identity _)) (q.read r (.identity _)))
    exact (Tape.choose test row.some (.none _ _)).cong fun y => by
      simp [compiledVisit,y.property,r]

variable {A : Type} [Fintype A]

omit [(x : X) → Field (K x)] [NeZero d] in
/-- Shape branches may use different native matrix dimensions. Their
resulting boxed keys share the same route encoding. -/
theorem keys_from_known_shape {T : Type} {shape : X → T}
    (known : Tests enc shape)
    (key : ∀ t,∀ x : {x // shape x = t},Key b d (K x.val))
    (read : ∀ t,Keys (fun x : {x // shape x = t} => enc x.val) (e.pull Subtype.val) (key t)) :
    ∃ selected : ∀ x,Key b d (K x),Keys enc e selected ∧
      ∀ t x,selected x.val = key t x := by
  let selected (x : X) := key (shape x) ⟨x,rfl⟩
  refine ⟨selected,?_ ,?_⟩
  · apply known.casesOn
    intro t
    apply (read t).congr
    rintro ⟨x,rfl⟩
    rfl
  · rintro t ⟨x,rfl⟩
    rfl

omit [(x : X) → Field (K x)] [NeZero d] in
/-- Keep an arbitrary semantic certificate on the exact key selected
by the finite shape dispatch. -/
theorem keys_from_known_shape_certified {T : Type} {shape : X → T}
    (known : Tests enc shape)
    (key : ∀ t,∀ x : {x // shape x = t},Key b d (K x.val))
    (read : ∀ t,Keys (fun x : {x // shape x = t} => enc x.val) (e.pull Subtype.val) (key t))
    (certificate : ∀ x,Key b d (K x) → Prop)
    (proved : ∀ t x,certificate x.val (key t x)) :
    ∃ selected : ∀ x,Key b d (K x),Keys enc e selected ∧
      ∀ x,certificate x (selected x) := by
  obtain ⟨selected,selectedRead,agrees⟩ := keys_from_known_shape known key read
  refine ⟨selected,selectedRead,?_⟩
  intro x
  rw [agrees (shape x) ⟨x,rfl⟩]
  exact proved (shape x) ⟨x,rfl⟩

omit [NeZero d] in
theorem pure_key_from_visit
    {M N : ∀ x,Matrix (Fin d) (Fin d) (K x)}
    (read : Tape enc (fun x => Tape.opt (keyCode (e.scalar x)))
      (fun x => routeVisitKey true true (source x) (target x) (P x) (Q x) (M x) (N x))) :
    Keys enc e (fun x => (source x,target x,ClassicalSum.Cycle.Transition.C (M x) (N x))) := by
  have some : ∀ x,(routeVisitKey true true (source x) (target x) (P x) (Q x) (M x) (N x)).isSome := by
    intro x
    rfl
  exact read.get some

include ops in
/-- On a pure query the program reads one primal column, its inverse,
and the two fitted slot frames. It then compiles all three branches. -/
theorem compiledVisit_of_native (ha : Tests enc active) (hp : Tests enc pure)
    (hs : Tape enc (fun _ => Tape.number) source) (ht : Tape enc (fun _ => Tape.number) target)
    (p : MatRead enc e P) (q : MatRead enc e Q)
    (s : ∀ y : PureCase (active := active) (pure := pure),SlotLift (P y.val) A)
    (t : ∀ y : PureCase (active := active) (pure := pure),SlotLift (Q y.val) A)
    (M N : ∀ y : PureCase (active := active) (pure := pure),Matrix A A (K y.val))
    (su : MatRead (fun y : PureCase (active := active) (pure := pure) => enc y.val)
      (e.pull Subtype.val) (fun y => (s y).U))
    (sv : MatRead (fun y : PureCase (active := active) (pure := pure) => enc y.val)
      (e.pull Subtype.val) (fun y => (s y).V))
    (tu : MatRead (fun y : PureCase (active := active) (pure := pure) => enc y.val)
      (e.pull Subtype.val) (fun y => (t y).U))
    (tv : MatRead (fun y : PureCase (active := active) (pure := pure) => enc y.val)
      (e.pull Subtype.val) (fun y => (t y).V))
    (m : MatRead (fun y : PureCase (active := active) (pure := pure) => enc y.val) (e.pull Subtype.val) M)
    (n : MatRead (fun y : PureCase (active := active) (pure := pure) => enc y.val) (e.pull Subtype.val) N) :
    ∃ visit : ∀ x,Option (Key b d (K x)),
      Tape enc (fun x => Tape.opt (keyCode (e.scalar x))) visit ∧
      ∀ y : PureCase (active := active) (pure := pure),
        visit y.val = some (source y.val,target y.val,ClassicalSum.Cycle.Transition.C
          ((s y).bridge (t y) (M y) (N y)) ((t y).bridge (s y) (N y) (M y))) := by
  let r : PureCase (active := active) (pure := pure) → X := Subtype.val
  let f := ops.read r (.identity _)
  let select (y : PureCase (active := active) (pure := pure)) :=
    (source y.val,target y.val,ClassicalSum.Cycle.Transition.C
      ((s y).bridge (t y) (M y) (N y)) ((t y).bridge (s y) (N y) (M y)))
  have first := SlotLift.bridge_read f su tv m n
  have second := SlotLift.bridge_read f tu sv n m
  have selected : Keys (fun y : PureCase (active := active) (pure := pure) => enc y.val)
      (e.pull r) select :=
    key_tape (hs.read r (.identity _)) (ht.read r (.identity _)) (pure_box_read f first second)
  refine ⟨compiledVisit (active := active) (pure := pure) (source := source) (target := target)
    (P := P) (Q := Q) select,compiledVisit_read ops ha hp hs ht p q select selected,?_⟩
  intro y
  simp [compiledVisit,y.property,select]

end Holant.Oracle.Transfer
