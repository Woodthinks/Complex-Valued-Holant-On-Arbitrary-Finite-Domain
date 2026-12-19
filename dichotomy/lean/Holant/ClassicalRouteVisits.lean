import Holant.ClassicalRouteOutput
import Holant.MachineCycleAligned

/-!
# Pairwise comparison of compatible visits

Two local assignments appear among the controls of one physical
family. Products of such pairs represent any two aligned histories.
The key step uses independent copy choices, including repeated visits
to the same physical vertex.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Tour
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U V W : Placement α D X} {A B E F : Map X X}

def Both (S : Set (Gate G D)) (U V : Placement α D X) (A B : Map X X) : Prop :=
  ∃ (R I : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype I) (_ : DecidableEq I)
    (P : Placement α D R) (T : I → Op R) (L : I → Map X X),
      Code S P T ∧ Available S P T V.dual U L ∧ ∃ i j, L i = A ∧ L j = B

theorem Both.append (H : Physical S) (h : Both S U V A B) (k : Both S V W E F) :
    Both S U W (A * E) (B * F) := by
  obtain ⟨R,I,_,_,_,_,P,T,L,hp,hl,i,j,rfl,rfl⟩ := h
  obtain ⟨R',I',_,_,_,_,P',T',L',hq,hk,i',j',rfl,rfl⟩ := k
  exact ⟨R' × R,I' × I,inferInstance,inferInstance,inferInstance,inferInstance,
    P'.pair P,prod T' T,_,hq.pair hp,compose H hq hp hk hl,(i',i),(j',j),rfl,rfl⟩

theorem Both.contradiction (H : Physical S) {P Q R M N : Op X}
    (h : Both S U V A B) (p : Step P Q M A True) (r : Step P R N B False)
    (hd : 1 < P.rank) : False := by
  obtain ⟨T,I,_,_,_,_,W,E,F,hw,hg,i,j,hi,hj⟩ := h
  obtain ⟨Y,hY,he⟩ := p.pure trivial
  exact pure_excludes_product_left H hw hg p.start r.finish hd hY
    (hi.trans he) (hj.trans (r.product id))

variable {n b : ℕ}

structure Visits (S : Set (Gate G D)) (X : Type) [Fintype X] (n b : ℕ) where
  V : End n → Placement α D X
  block : Station n b → Op X
  choose : Station n b → Type
  go : ∀ x, choose x → Option (Station n b)
  exit : ∀ x, choose x → End n → Op X
  coeff : ∀ x, choose x → End n → Op X
  pass : ∀ x, choose x → End n → Map X X
  agrees : ∀ x a u, go x a = some u → exit x a u.1 = block u
  step : ∀ x a z, Step (block x) (exit x a z) (coeff x a z) (pass x a z)
    ((go x a).map Prod.fst = some z)
  common : ∀ x y, x.1 = y.1 → ∀ a c z,
    Both S (V x.1) (V z) (pass x a z) (pass y c z)

namespace Visits

variable (L : Visits S X n b)

def rule (x u : Station n b) := ∃ a, L.go x a = some u

omit [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem selected (x : Station n b) (a : L.choose x) {u : Station n b}
    (h : L.go x a = some u) :
    Step (L.block x) (L.block u) (L.coeff x a u.1) (L.pass x a u.1) True := by
  have he := L.step x a u.1
  rw [L.agrees x a u h,h] at he
  simpa using he

omit [DecidableEq X] [DecidableEq D] [Nonempty D] in
theorem occupancy (x u : Station n b) (t : L.rule x u) :
    Nonempty (L.choose x) := ⟨t.choose⟩

end Visits

end Route

end Holant.Pauli

