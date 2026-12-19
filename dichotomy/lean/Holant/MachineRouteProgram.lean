import Holant.MachineRouteNames

/-!
# Transition tests on the actual prefix alphabets

Raw access is to an initial key, an update on keys, and a terminal
predicate. Every bounded label used by the support compiler is
converted to its key by the same enumeration as the one used for
determining the alphabet size.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing

variable {U : Type} {enc : U → Word} {X A : U → Type} {w : ℕ}
variable {x : ∀ u, X u → Word} {a : ∀ u, A u → Word}
variable [∀ u, DecidableEq (A u)] {P : ∀ u, Plan (X u) (A u)}

structure KeyAccess (enc : U → Word) {X A : U → Type} [∀ u, DecidableEq (A u)]
    (x : ∀ u, X u → Word) (a : ∀ u, A u → Word) (P : ∀ u, Plan (X u) (A u)) (w : ℕ) :
    Prop extends Names enc a P w where
  enter : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (y : ∀ j, X (r j)),
    Computes src (fun j => enc (r j)) → Tape src (fun j => x (r j)) y →
    Tape src (fun j => Tape.opt (a (r j))) (fun j => (P (r j)).enter (y j))
  act : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (i : ∀ j, Fin (P (r j)).steps)
    (y : ∀ j, X (r j)) (v : ∀ j, A (r j)),
    Computes src (fun j => enc (r j)) → Counts src (fun j => (i j).val) →
    Tape src (fun j => x (r j)) y → Tape src (fun j => a (r j)) v →
    Tape src (fun j => Tape.opt (a (r j))) (fun j => (P (r j)).act (i j) (y j) (v j))
  winning : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (v : ∀ j, A (r j)),
    Computes src (fun j => enc (r j)) → Tape src (fun j => a (r j)) v →
    Tests src (fun j => (P (r j)).winning (v j))

structure Access (enc : U → Word) {X : U → Type} (x : ∀ u, X u → Word)
    (T : ∀ u, Test (X u)) (w : ℕ) : Prop where
  steps : Counts enc (fun u => (T u).steps)
  width : ∀ u i, (T u).size i ≤ w
  size : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (i : ∀ j, Fin ((T (r j)).steps+1)),
    Computes src (fun j => enc (r j)) → Counts src (fun j => (i j).val) →
    Counts src (fun j => (T (r j)).size (i j))
  start : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (y : ∀ j, X (r j))
    (v : ∀ j, Fin ((T (r j)).size 0)),
    Computes src (fun j => enc (r j)) → Tape src (fun j => x (r j)) y →
    Counts src (fun j => (v j).val) → Tests src (fun j => (T (r j)).start (y j) (v j))
  transition : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (i : ∀ j, Fin (T (r j)).steps)
    (y : ∀ j, X (r j)) (v : ∀ j, Fin ((T (r j)).size (i j).castSucc))
    (z : ∀ j, Fin ((T (r j)).size (i j).succ)),
    Computes src (fun j => enc (r j)) → Counts src (fun j => (i j).val) →
    Tape src (fun j => x (r j)) y → Counts src (fun j => (v j).val) →
    Counts src (fun j => (z j).val) →
    Tests src (fun j => (T (r j)).transition (i j) (y j) (v j) (z j))
  terminal : ∀ {Y : Type} {src : Y → Word} (r : Y → U)
    (v : ∀ j, Fin ((T (r j)).size (Fin.last (T (r j)).steps))),
    Computes src (fun j => enc (r j)) → Counts src (fun j => (v j).val) →
    Tests src (fun j => (T (r j)).terminal (v j))

theorem opt_inj {B : Type} {f : B → Word} (h : Function.Injective f) :
    Function.Injective (Tape.opt f) := by
  rintro (_|v) (_|w) ht <;> simp [Tape.opt,h.eq_iff] at ht ⊢
  assumption

theorem KeyAccess.access (h : KeyAccess enc x a P w) :
    Access enc x (fun u => (P u).test) w where
  steps := h.steps
  width := h.width
  size r i hr hi := (h.read r hr).size (i := i) hi
  start r y v hr hy hv :=
    ((h.enter r y hr hy).eq ((h.read r hr).key (i := fun _ => 0) (j := v)
      (.const _ 0) hv).some (fun j => opt_inj (h.unique (r j)))).decide
  transition := by
    intro Y src r i y v z hr hi hy hv hz
    have q := h.read r hr
    have l := q.key (i := fun j => (i j).castSucc) (j := v) hi hv
    have b := q.key (i := fun j => (i j).succ) (j := z) (hi.add (.const _ 1)) hz
    exact ((h.act r i y _ hr hi hy l).eq b.some (fun j => opt_inj (h.unique _))).decide
  terminal r v hr hv :=
    h.winning r _ hr ((h.read r hr).key (i := fun j => Fin.last (P (r j)).steps)
      (j := v) (h.steps.read r hr) hv)

end Holant.Oracle.Routing
