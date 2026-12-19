import Holant.MachineRouteTerminalRead
import Holant.MachinePreparedRegistered
import Holant.MachineRouteNativeSource
import Holant.MachineTransitionPrimal

/-! Route rows read head projectors by physical wire, then use one
computed visit box for every appearance of the same formal transition. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data

open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Tour Oracle.Transfer
open ClassicalSum ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X D A : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K} {b d r : ℕ}
  (R : ∀ x,(S x).C → Fin b → Fin d → Matrix A A (K x)) (index : Fin r ≃ A)

def routeProjector (x : X) (s : End ((S x).formalSize d)) (j : Fin b) : Matrix (Fin r) (Fin r) (K x) :=
  (formalSlotProjector R x s j).submatrix index index

def routeAnchor (x : X) (s : End ((S x).formalSize d)) (j : Fin b) : Option (Key b r (K x)) :=
  if routeProjector R index x s j = 0 then none else some (j,j,ClassicalSum.Cycle.Transition.Y (routeProjector R index x s j))

variable [NeZero b] [NeZero d] [NeZero r]

omit [NeZero r] in
theorem InputData.read_route_projector (h : InputData enc S)
    (read : ∀ j i,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun w => R w.1 w.2 j i))
    {s : ∀ x,End ((S x).formalSize d)} {j : X → Fin b}
    (hs : Tape enc (fun _ => endCode) s) (hj : Counts enc (fun x => (j x).val)) :
    MatRead enc e (fun x => routeProjector R index x (s x) (j x)) :=
  fun a b => h.formal_slot_projector read hs hj (index a) (index b)

theorem InputData.read_route_anchor (h : InputData enc S) (ops : e.RingOps false (fun _ => True) enc)
    (read : ∀ j i,MatRead ((wireIndex S).inspect enc) (e.pull Sigma.fst) (fun w => R w.1 w.2 j i))
    {s : ∀ x,End ((S x).formalSize d)} {j : X → Fin b}
    (hs : Tape enc (fun _ => endCode) s) (hj : Tape enc (fun _ => Tape.number) j) :
    Tape enc (fun x => Tape.opt (keyCode (e.scalar x))) (fun x => routeAnchor R index x (s x) (j x)) := by
  have p := h.read_route_projector R index read hs hj.finite
  let yes : Keys enc e (fun x => (j x,j x,ClassicalSum.Cycle.Transition.Y (routeProjector R index x (s x) (j x)))) :=
    start_key_tape hj p ops
  exact (Tape.choose (p.eq (MatRead.zero ops _ _)) (.none _ _) yes.some).cong fun _ => rfl

end Holant.Channel.Filtration.Data

namespace Holant.Oracle.Transfer

open Matrix Tour Chart ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x, Field (K x)]
  {e : Oracle.Index K} {b d : ℕ} [NeZero d]

/-- Inactive visits have no key. A product passage always uses the two
computed endpoint projectors, and a pure passage uses its two computed
reciprocal matrix-space coefficients. -/
def routeVisitKey {K₀ : Type} [Field K₀] (active pure : Bool) (i j : Fin b)
    (P Q M N : Matrix (Fin d) (Fin d) K₀) : Option (Key b d K₀) :=
  if active then some (i,j,if pure then C M N else Z P Q) else none

theorem read_route_visit_key (ops : e.RingOps false (fun _ => True) enc)
    {active pure : X → Bool} (ha : Tests enc active) (ht : Tests enc pure)
    {i j : X → Fin b} (hi : Tape enc (fun _ => Tape.number) i) (hj : Tape enc (fun _ => Tape.number) j)
    {P Q M N : ∀ x,Matrix (Fin d) (Fin d) (K x)}
    (hp : MatRead enc e P) (hq : MatRead enc e Q) (hm : MatRead enc e M) (hn : MatRead enc e N) :
    Tape enc (fun x => Tape.opt (keyCode (e.scalar x))) (fun x => routeVisitKey (active x) (pure x)
      (i x) (j x) (P x) (Q x) (M x) (N x)) := by
  let positive : Keys enc e (fun x => (i x,j x,C (M x) (N x))) :=
    key_tape hi hj (pure_box_read ops hm hn)
  let reset : Keys enc e (fun x => (i x,j x,Z (P x) (Q x))) :=
    key_tape hi hj (product_box_read ops hp hq)
  have test (l : X → Bool) (h : Tests enc l) : Tests enc (fun x => l x = true) :=
    h.map (· = true)
  refine (Tape.choose (test active ha) (Tape.choose (test pure ht) positive.some reset.some) (.none _ _)).cong ?_
  intro x
  cases active x <;> cases pure x <;> rfl

omit [NeZero d] in
theorem routeVisitKey_step {F : Type} [Field F]
    {P Q M N : Matrix (Fin d) (Fin d) F} {pure : Bool} (i j : Fin b)
    (hp : Support P) (hq : Support Q) (h : pure = true → Pure P Q M N) :
    ∃ T, routeVisitKey true pure i j P Q M N = some (i,j,T) ∧ Step P Q M T (pure = true) := by
  cases pure with
  | false => exact ⟨Z P Q,rfl,⟨hp,hq,fun e => (Bool.false_ne_true e).elim,fun _ => rfl⟩⟩
  | true => exact ⟨C M N,rfl,⟨hp,hq,fun _ => ⟨N,h rfl,rfl⟩,fun e => (e rfl).elim⟩⟩

end Holant.Oracle.Transfer
