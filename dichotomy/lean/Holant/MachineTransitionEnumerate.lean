import Holant.MachineTransitionAccess
import Holant.MachineScope

/-! The initial and one-step transfer lists are obtained by enumerating
the physical choices in one vertex's scope. The same local read serves
both the enumeration and the query on an actual physical assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Oracle.Transfer
open ClassicalSum Transitions Tour

variable {K : Type} {n b d : ℕ}

structure VisitsAt (S : Schema) (n b d : ℕ) (K : Type) where
  scope : End n → List S.I
  start : End n → Row S.D → Option (Key b d K)
  step : End n → End n → Row S.D → Option (Key b d K)

namespace VisitsAt
variable {S : Schema} (V : VisitsAt S n b d K) (base : Row S.D)

def localTable : Local (Row S.D) S.I n b d K where
  initial s := (Constraint.choices S.L base (V.scope s)).filterMap (V.start s)
  options s t := (Constraint.choices S.L base (V.scope s)).filterMap (V.step s t)
  enter := V.start
  action := V.step
  scope := V.scope

def Reads : Prop :=
  ∀ s x y, (∀ i ∈ V.scope s, x i = y i) →
    V.start s x = V.start s y ∧ ∀ t, V.step s t x = V.step s t y

theorem supported (h : V.Reads) (x : Row S.D) : (V.localTable base).supported x := by
  constructor
  · intro s z hz
    obtain ⟨y,hy,he⟩ := Constraint.choices_cover S.L base (V.scope s) x
    exact List.mem_filterMap.mpr ⟨y,hy,(h s y x he).1.trans hz⟩
  · intro s t z hz
    obtain ⟨y,hy,he⟩ := Constraint.choices_cover S.L base (V.scope s) x
    exact List.mem_filterMap.mpr ⟨y,hy,((h s y x he).2 t).trans hz⟩

theorem initial_iff (h : V.Reads) (s : End n) (z : Key b d K) :
    z ∈ (V.localTable base).initial s ↔ ∃ x,V.start s x = some z := by
  constructor
  · intro hz
    obtain ⟨y,_,e⟩ := List.mem_filterMap.mp hz
    exact ⟨y,e⟩
  · rintro ⟨x,e⟩
    exact (V.supported base h x).1 s z e

theorem options_iff (h : V.Reads) (s t : End n) (z : Key b d K) :
    z ∈ (V.localTable base).options s t ↔ ∃ x,V.step s t x = some z := by
  constructor
  · intro hz
    obtain ⟨y,_,e⟩ := List.mem_filterMap.mp hz
    exact ⟨y,e⟩
  · rintro ⟨x,e⟩
    exact (V.supported base h x).2 s t z e

end VisitsAt

variable {X : Type} {enc : X → Word} {S : X → Schema} {n : X → ℕ}
  {K : X → Type} {e : Index K} {V : ∀ x,VisitsAt (S x) (n x) b d (K x)}
  {base : ∀ x,Row (S x).D} {m w : ℕ}

structure ReadVisits (enc : X → Word) (e : Index K)
    (V : ∀ x,VisitsAt (S x) (n x) b d (K x)) : Prop where
  scope : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s : ∀ y,End (n (r y))),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) s →
    Tape code (fun y => Tape.array (S (r y)).name) (fun y => (V (r y)).scope (s y))
  start : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s : ∀ y,End (n (r y)))
    (a : ∀ y,Row (S (r y)).D), Computes code (fun y => enc (r y)) →
    Tape code (fun _ => endCode) s → Tape code (fun y => (S (r y)).row) a →
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y)))) (fun y => (V (r y)).start (s y) (a y))
  step : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s t : ∀ y,End (n (r y)))
    (a : ∀ y,Row (S (r y)).D), Computes code (fun y => enc (r y)) →
    Tape code (fun _ => endCode) s → Tape code (fun _ => endCode) t →
    Tape code (fun y => (S (r y)).row) a →
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y)))) (fun y => (V (r y)).step (s y) (t y) (a y))

theorem ReadVisits.locally (h : ReadVisits enc e V) (g : Catalogued enc S w)
    (hbase : Tape enc (fun x => (S x).row) base)
    (short : ∀ x s, ((V x).scope s).length ≤ m) :
    Locally enc (fun x => (S x).row) e (fun x => (V x).localTable (base x)) where
  enter r s a hr hs ha := h.start r s a hr hs ha
  action r s t a hr hs ht ha := h.step r s t a hr hs ht ha
  initial r s hr hs := by
    apply ((g.read r hr).scopeValues (hbase.read r hr) (h.scope r s hr hs)
      (fun y => short (r y) (s y))).filterMap
    intro Y code q a hq ha
    exact h.start (r ∘ q) (fun y => s (q y)) a (hr.read q hq) (hs.read q hq) ha
  options r s t hr hs ht := by
    apply ((g.read r hr).scopeValues (hbase.read r hr) (h.scope r s hr hs)
      (fun y => short (r y) (s y))).filterMap
    intro Y code q a hq ha
    exact h.step (r ∘ q) (fun y => s (q y)) (fun y => t (q y)) a (hr.read q hq)
      (hs.read q hq) (ht.read q hq) ha

end Holant.Oracle.Transfer
