import Holant.ResidueTerminalAlphabet
import Holant.MachineRouteTerminalTables

/-! The physical row for a route is the computed terminal sector word.
Its local query reads only the wires at the visited input vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.TerminalAlphabet

open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Transfer Oracle.Tour
  ClassicalSum ClassicalSum.Cycle ClassicalSum.Cycle.Transition Physical
open scoped Classical

variable {X D A : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K} {d r w : ℕ}
  (P : ∀ a : HeadRequest S, Fin d → Matrix D D (K a.1)) (bound : d ≤ w)
  (R : ∀ x, (S x).C → Fin d → Fin d → Matrix A A (K x)) (index : Fin r ≃ A)

local notation "U" => sort P bound
local notation "Ends" => fun x : X => End (Data.formalSize (S x) d)
local notation "Row" => fun x : X => Transitions.Row (Schema.D (Oracle.Sorted.schema (U x)))
local notation "SiteOf" => fun (x : X) (s : Ends x) => Sigma.fst (Data.formalIncidence (S x) s)

def routeScope (x : X) (s : Ends x) : List (S x).C := (S x).vertexWires (SiteOf x s)

def visitLabels (x : X) (s : Ends x) (a : Row x) (i : (S x).I (SiteOf x s)) : Fin d :=
  selected P (h := bound) x a (edge (S x).pin (SiteOf x s) i)

variable (visit : ∀ (x : X) (s _t : End ((S x).formalSize d)), ((S x).I ((S x).formalIncidence s).1 → Fin d) → Option (Oracle.Transfer.Key d r (K x)))

def routeVisits (x : X) : VisitsAt (U x).schema ((S x).formalSize d) d r (K x) where
  scope := routeScope (S := S) (d := d) x
  start s a := routeAnchor R index x s (selected P (h := bound) x a ((S x).formalWire s))
  step s t a := visit x s t (visitLabels P bound x s a)

omit [Fintype D] in
private theorem scope_contains (x : X) (s : Ends x) (i : (S x).I (SiteOf x s)) :
    edge (S x).pin (SiteOf x s) i ∈ routeScope x s :=
  List.mem_map.mpr ⟨i,((S x).pos (SiteOf x s)).complete i,rfl⟩

omit [Fintype D] in
private theorem scope_contains_start (x : X) (s : Ends x) :
    (S x).formalWire s ∈ routeScope x s := by
  have h := scope_contains x s ((S x).formalIncidence s).2
  have e := congrArg Prod.fst ((S x).pin.apply_symm_apply ((S x).formalWire s,s.2))
  change ((S x).pin ((S x).pin.symm ((S x).formalWire s,s.2))).1 ∈ routeScope x s at h
  rw [e] at h
  exact h

theorem routeVisits_depend (x : X) : (routeVisits P bound R index visit x).Reads := by
  intro s a b h
  constructor
  · change routeAnchor R index x s (selected P (h := bound) x a ((S x).formalWire s)) =
      routeAnchor R index x s (selected P (h := bound) x b ((S x).formalWire s))
    exact congrArg (routeAnchor R index x s) (congrArg (select P ⟨x,(S x).formalWire s⟩)
      (h _ (scope_contains_start x s)))
  · intro t
    change visit x s t (visitLabels P bound x s a) = visit x s t (visitLabels P bound x s b)
    exact congrArg (visit x s t) (funext fun i =>
      congrArg (select P ⟨x,edge (S x).pin (SiteOf x s) i⟩) (h _ (scope_contains x s i)))

omit [Fintype D] in
theorem routeScope_small {m : ℕ} (arity : ∀ x v, Fintype.card ((S x).I v) ≤ m) (x : X) (s : Ends x) :
    (routeScope x s).length ≤ m := by
  rw [routeScope,vertexWires_length]
  exact arity _ _

variable (data : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
  (pRead : ∀ j,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun a => P a j))
  (rRead : ∀ j i,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun a => R a.1 a.2 j i))

include data ops pRead in
theorem routeLabel_at_wire {Y : Type} {code : Y → Word} (u : Y → X)
    (a : ∀ y,Row (u y)) (wire : ∀ y,(S (u y)).C)
    (hu : Computes code (fun y => enc (u y))) (ha : Tape code (fun y => (U (u y)).schema.row) a)
    (hw : Read code (fun y => (S (u y)).wires) wire) :
    Tape code (fun _ => Tape.number) (fun y => selected P (h := bound) (u y) (a y) (wire y)) := by
  have letter := ((catalog P data ops pRead bound).read u hu).cell ha hw
  exact read_selected P data ops pRead u wire (fun y => a y (wire y)) hu hw letter.finite

variable [NeZero d] [NeZero r]

include data ops pRead rRead in
theorem routeVisits_read
    (readVisit : ∀ {Y : Type} {code : Y → Word} (u : Y → X) (s t : ∀ y,Ends (u y))
      (a : ∀ y,Row (u y)), Computes code (fun y => enc (u y)) →
      Tape code (fun _ => endCode) s → Tape code (fun _ => endCode) t →
      Tape code (fun y => (U (u y)).schema.row) a →
      Tape code (fun y => Tape.opt (keyCode (e.scalar (u y))))
        (fun y => visit (u y) (s y) (t y) (visitLabels P bound (u y) (s y) (a y)))) :
    ReadVisits enc e (routeVisits P bound R index visit) where
  scope u s hu hs := formal_scope data u s hu hs
  start u s a hu hs ha := by
    let wire (y : _) := (S (u y)).formalWire (s y)
    have hw : Read _ (fun y => (S (u y)).wires) wire :=
      Book.at_slot (data.wires.read u hu) (fun y => (finProdFinEquiv.symm (s y).1).1)
        (hs.fst.finite.div (.const _ d))
    have label := routeLabel_at_wire P bound data ops pRead u a wire hu ha hw
    let up : HeadRequest (S ∘ u) → HeadRequest S := fun q => ⟨u q.1,q.2⟩
    let widx := wireIndex (S ∘ u)
    have reads : Computes (widx.inspect _) (fun q => (wireIndex S).inspect enc (up q)) :=
      (wireIndex S).call (a := u ∘ Sigma.fst) (hu.read Sigma.fst widx.origin) widx.element
    exact (data.read u hu).read_route_anchor (fun y a => R (u y) a) index (ops.read u hu)
      (fun i j => (rRead i j).read up reads) hs label
  step u s t a hu hs ht ha := readVisit u s t a hu hs ht ha

include data ops pRead in
omit [NeZero d] [NeZero r] in
theorem routeVisits_prepared {m : ℕ}
    (read : ReadVisits enc e (routeVisits P bound R index visit))
    {V : X → Oracle.Sorted (Routing.Alphabet w)} (lines : Catalogued enc (fun x => (V x).schema) w)
    {g : ∀ x,Guide ((S x).formalSize d) d} (guide : Guided enc g)
    (live : ∀ a,0 < (labels P a).length)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Prepared enc e U V g
      (fun x => (routeVisits P bound R index visit x).localTable (base P (h := bound) live x)) m where
  inputs := catalog P data ops pRead bound
  lines := lines
  guided := guide
  tables := read.locally (catalog P data ops pRead bound) (read_base P data ops pRead bound live)
    (routeScope_small arity)
  short := routeScope_small arity
  places u s hu hs := formal_scope data u s hu hs

/-- Histories can use all allowed local port labels. Actual row reads
still use one common label for the two ends of each physical wire. -/
def visitBook (x : X) (s : Ends x) : Book ((S x).I (SiteOf x s) → Fin d) :=
  Book.functions ((S x).pos (SiteOf x s)) (fun _ => Book.fin d)

def independentRouteTable (x : X) : Site (U x) ((S x).formalSize d) d r (K x) where
  initial s := (labels P ⟨x,(S x).formalWire s⟩).filterMap (routeAnchor R index x s)
  options s t := (visitBook x s).entries.filterMap (visit x s t)
  enter := (routeVisits P bound R index visit x).start
  action := (routeVisits P bound R index visit x).step
  scope := routeScope (S := S) (d := d) x

omit [NeZero d] [NeZero r] in
theorem independentRouteTable_depend (x : X) : Site.Reads (independentRouteTable P bound R index visit x) :=
  routeVisits_depend P bound R index visit x

include data ops pRead in
omit [NeZero d] in
theorem read_visit_labels {Y : Type} {code : Y → Word} (u : Y → X) (s : ∀ y,Ends (u y))
    (a : ∀ y,Row (u y)) (hu : Computes code (fun y => enc (u y)))
    (hs : Tape code (fun _ => endCode) s) (ha : Tape code (fun y => (U (u y)).schema.row) a) :
    Read code (fun y => visitBook (u y) (s y)) (fun y => visitLabels P bound (u y) (s y) (a y)) := by
  let v (y : Y) := SiteOf (u y) (s y)
  have node : Read code (fun y => (S (u y)).nodes) v := Book.first ((data.read u hu).formal_end hs).1
  have ports := data.pos u v hu node
  apply Book.tabulate ports
  intro Z src q i hq hi
  have root := hu.read q hq
  have wire := (data.pin (u ∘ q) (fun y => v (q y)) i root (node.read _ hq) hi).1
  exact routeLabel_at_wire P bound data ops pRead (u ∘ q) (fun y => a (q y)) _ root (ha.read _ hq) wire

include data ops rRead in
theorem read_anchor_at_end {Y : Type} {code : Y → Word} (u : Y → X) (s : ∀ y,Ends (u y)) (j : Y → Fin d)
    (hu : Computes code (fun y => enc (u y))) (hs : Tape code (fun _ => endCode) s)
    (label : Tape code (fun _ => Tape.number) j) :
    Tape code (fun y => Tape.opt (keyCode (e.scalar (u y)))) (fun y => routeAnchor R index (u y) (s y) (j y)) := by
  let up : HeadRequest (S ∘ u) → HeadRequest S := fun q => ⟨u q.1,q.2⟩
  let widx := wireIndex (S ∘ u)
  have reads : Computes (widx.inspect code) (fun q => (wireIndex S).inspect enc (up q)) :=
    (wireIndex S).call (a := u ∘ Sigma.fst) (hu.read Sigma.fst widx.origin) widx.element
  exact (data.read u hu).read_route_anchor (fun y a => R (u y) a) index (ops.read u hu)
    (fun i j => (rRead i j).read up reads) hs label

include data ops pRead rRead in
theorem independentRouteTable_read {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (readVisit : ∀ {Y : Type} {code : Y → Word} (u : Y → X) (s t : ∀ y,Ends (u y))
      (a : ∀ y,(S (u y)).I (SiteOf (u y) (s y)) → Fin d), Computes code (fun y => enc (u y)) →
      Tape code (fun _ => endCode) s → Tape code (fun _ => endCode) t →
      Read code (fun y => visitBook (u y) (s y)) a →
      Tape code (fun y => Tape.opt (keyCode (e.scalar (u y)))) (fun y => visit (u y) (s y) (t y) (a y))) :
    Locally enc (fun x => (U x).schema.row) e (independentRouteTable P bound R index visit) where
  initial u s hu hs := by
    let wire (y : _) := (S (u y)).formalWire (s y)
    have hw : Read _ (fun y => (S (u y)).wires) wire :=
      Book.at_slot (data.wires.read u hu) (fun y => (finProdFinEquiv.symm (s y).1).1)
        (hs.fst.finite.div (.const _ d))
    have h := (read_labels P ops pRead).read (fun y => ⟨u y,wire y⟩) (head_call data u wire hu hw)
    apply h.filterMap (f := fun y => routeAnchor R index (u y) (s y))
    intro Z src q j hq hj
    exact read_anchor_at_end R index data ops rRead (u ∘ q) (fun y => s (q y)) j (hu.read q hq) (hs.read q hq) hj
  options u s t hu hs ht := by
    let v (y : _) := SiteOf (u y) (s y)
    have node : Read _ (fun y => (S (u y)).nodes) v := Book.first ((data.read u hu).formal_end hs).1
    have names : Listable _ (fun y => visitBook (u y) (s y)) :=
      Book.list_functions (data.pos u v hu node)
        (fun y => (Book.length (fun y => (S (u y)).pos (v y)) y).le.trans (arity (u y) (v y)))
        (fun _ _ _ _ => Book.list_fin (.const _ d))
    apply names.filterMap (f := fun y => visit (u y) (s y) (t y))
    intro Z src q a hq ha
    exact readVisit (u ∘ q) (fun y => s (q y)) (fun y => t (q y)) a (hu.read q hq) (hs.read q hq) (ht.read q hq) ha
  enter u s a hu hs ha := by
    let wire (y : _) := (S (u y)).formalWire (s y)
    have hw : Read _ (fun y => (S (u y)).wires) wire :=
      Book.at_slot (data.wires.read u hu) (fun y => (finProdFinEquiv.symm (s y).1).1)
        (hs.fst.finite.div (.const _ d))
    exact read_anchor_at_end R index data ops rRead u s _ hu hs
      (routeLabel_at_wire P bound data ops pRead u a wire hu ha hw)
  action u s t a hu hs ht ha :=
    readVisit u s t _ hu hs ht (read_visit_labels P bound data ops pRead u s a hu hs ha)

include data ops pRead in
omit [NeZero d] [NeZero r] in
theorem independentRouteTable_prepared {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (read : Locally enc (fun x => (U x).schema.row) e (independentRouteTable P bound R index visit))
    {V : X → Oracle.Sorted (Routing.Alphabet w)} (lines : Catalogued enc (fun x => (V x).schema) w)
    {g : ∀ x, Guide ((S x).formalSize d) d} (guide : Guided enc g) :
    Prepared enc e U V g (independentRouteTable P bound R index visit) m where
  inputs := catalog P data ops pRead bound
  lines := lines
  guided := guide
  tables := read
  short := routeScope_small arity
  places u s hu hs := formal_scope data u s hu hs

end Holant.Channel.Filtration.Data.TerminalAlphabet
