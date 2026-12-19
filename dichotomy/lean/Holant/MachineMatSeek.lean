import Holant.MachineMatRead
import Holant.MachinePushing

/-!
# Machine search on a local matrix space

These bounded quantifiers range over all matrices on a pair of fixed
local sets. In particular the push equations can be tested directly
on a ket without being given the second operator.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
variable {X A B C : Type} {enc : X → Word} {K : X → Type} {e : Index K}
  [Fintype A] [Fintype B] [∀ x, Field (K x)] (g : e.RingOps false (fun _ => True) enc)
namespace MatRead

def array (A B : Type) [Fintype A] [Fintype B] (e : Index K) : Index
    (fun x => Matrix A B (K x)) :=
  (e.columns (A × B)).rename (fun _ =>
    ⟨fun M t => M t.1 t.2,fun v => Matrix.of fun i j => v (i,j),
      fun _ => rfl,fun _ => rfl⟩)

include g
theorem item {v : ∀ x, Matrix A B (K x)} :
    (array A B e).Item false (fun _ => True) enc v ↔ MatRead enc e v := by
  have u := Index.columns_item g.clock (B := A × B) (fun x t => v x t.1 t.2)
  exact u.trans ⟨fun h i j => h (i,j),fun h t => h t.1 t.2⟩

variable (p : ∀ x, Matrix A B (K x) → Prop)
variable (test : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, Matrix A B (K (r y))),
  Computes code (fun y => enc (r y)) → MatRead code (e.pull r) v →
  Tests code (fun y => p (r y) (v y)))
include test

theorem every : Tests enc (fun x => ∀ v, p x v) := by
  apply (array A B e).every _ (Index.columns_clock g.clock (A × B))
  intro Y code r v hr hv
  exact test r v hr ((item (g.read r hr)).mp hv)

theorem some : Tests enc (fun x => ∃ v, p x v) := by
  apply (array A B e).existsSome _ (Index.columns_clock g.clock (A × B))
  intro Y code r v hr hv
  exact test r v hr ((item (g.read r hr)).mp hv)

set_option maxHeartbeats 600000 in
theorem choose (h : ∀ x, ∃ v, p x v) :
    ∃ v : ∀ x, Matrix A B (K x), MatRead enc e v ∧ ∀ x, p x (v x) := by
  let b := array A B e
  have c := b.origin (ε := false) (ok := fun _ => True) (enc := enc)
  have r := test Sigma.fst Sigma.snd c
    ((item (A := A) (B := B) (v := fun y => y.2) (g.read Sigma.fst c)).mp (b.element (enc := enc)))
  obtain ⟨v,hv,z⟩ := b.witness p (Index.columns_clock g.clock (A × B)) r h
  exact ⟨v,(item g).mp hv,z⟩

end MatRead

open scoped Kronecker
variable [DecidableEq A] [DecidableEq B]
include g
theorem Pushed.test [Fintype C] {F : ∀ x, Matrix (A × B) C (K x)} {D : ∀ x, Matrix A A (K x)}
    (hf : MatRead enc e F) (hd : MatRead enc e D) :
    Tests enc (fun x => Pushed (F x) (D x)) := by
  apply MatRead.some g (fun x (E : Matrix B B (K x)) =>
    (D x ⊗ₖ (1 : Matrix B B (K x))) * F x = ((1 : Matrix A A (K x)) ⊗ₖ E) * F x)
  intro Y code r E hr hE
  have f := g.read r hr
  exact (MatRead.mul f (MatRead.pair f (hd.read _ hr) (MatRead.one f B)) (hf.read _ hr)).eq
    (MatRead.mul f (MatRead.pair f (MatRead.one f A) hE) (hf.read _ hr))

end Holant.Oracle.Chart
