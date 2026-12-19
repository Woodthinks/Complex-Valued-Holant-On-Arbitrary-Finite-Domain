import Holant.MachineExecution
import Holant.MachineCacheBounds

/-!
# Polynomial-time machine for the scalar evaluator

All calls to the learned search routines during a stage are discharged
at that stage. Only the certificates and a list of weighted lookup
instructions survive. Neither correctness nor a time bound here uses
an oracle for the Mal'tsev operations themselves.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Entries
open Encoding Transitions ClassicalSum Evaluating

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {K : X → Type} {e : Index K} [∀ x, Field (K x)]
variable [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
variable {p : ∀ x, Register (S x).D (K x)} {i : ∀ x, (S x).I}
variable {f : ∀ x, Row (S x).D → K x} {q : ∀ x, Search (S x).D}
variable (g : Catalogued enc S d) (b : e.RingOps false (fun _ => True) enc)
variable (h : Entries enc S e f) (m : ℕ)
include g b h

theorem append (hp : Tape enc (fun x => (S x).reg (e.scalar x)) p)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => (S x).reg (e.scalar x))
      (fun x => Evaluating.append (S x).L m (f x) (p x) (i x)) := by
  let Q := fun x => Learning.offline (S x).L (p x).2
  let P := fun x => projected (i x) (Q x)
  let F := fun x => rows (i x) ((Evaluating.code (S x).L (p x).1).run (f x))
  have z := h.program g b hp.fst
  have r : Searchable enc S Q := g.searchable hp.snd
  have w : Searchable enc S P := r.projected g hi
  have j := z.items g b hi (q := P) @w m
  have a : Searchable enc S (fun x =>
      ClassicalSum.unionQuery (S x).L.order (S x).L.values ((S x).L.values (i x)) (P x) (F x)) :=
    z.unionQuery g b hi (q := P) @w
  exact ((hi.instr (e := e) j).cons hp.fst).of_pair (a.compile g m)

variable (r : Searchable enc S q)
include r

theorem build {is : ∀ x, List (S x).I} (hi : Tape enc (fun x => Tape.array (S x).name) is) :
    Tape enc (fun x => (S x).reg (e.scalar x))
    (fun x => Evaluating.build (S x).L m (q x) (f x) (is x)) := by
  refine hi.suffixes (fun x => Evaluating.build (S x).L m (q x) (f x))
    ((Tape.nil _ (fun x => (S x).instr (e.scalar x))).of_pair (r.compile g m))
    ?_ (g.codeSize b.clock hi.count) ?_
  · intro Y code u i t hu hi _ ht
    exact (h.read u hu).append (g.read _ hu) (b.read _ hu) m ht hi
  · intro x k _
    have c := Fintype.card_congr (e.slot x)
    rw [Fintype.card_fin] at c
    exact (S x).build_bound (g.narrow x) _ (e.scalar_size x) c _ _ _
      (List.drop_sublist _ _).length_le

theorem evaluate :
    e.Item false (fun _ => True) enc (fun x => ClassicalSum.evaluate (S x).L m (q x) (f x)) := by
  have a := h.program g b (h.build g b m (q := q) @r g.ordered).fst
  have t : Tape enc (fun x => Tape.opt (S x).row) (fun x => q x (Learning.emptyPins (S x).D)) :=
    r id _ (.identity _) g.emptyPins
  apply Tape.item
  apply t.splitOption
  · intro Y code u hu he
    exact (b.zero.read u hu).tape.cong (fun y => by simp [ClassicalSum.evaluate,he])
  · intro Y code u x hu hx he
    exact (a.call u x hu hx).tape.cong (fun y => by
      simp only [ClassicalSum.evaluate,he,← Evaluating.decode_build]
      rfl)

end Holant.Oracle.Entries
