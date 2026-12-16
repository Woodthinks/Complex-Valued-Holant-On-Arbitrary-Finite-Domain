import Holant.MachineElementProduct
import Holant.MachineDenominators
import Holant.MachineTransform

/-! Random access to nested tables represented as self-delimiting words.
Access and the two index encodings use the same stack program semantics as
the Holant oracle. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

open Holant.Encoding (push push_length pack vector)
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {n : X → ℕ}

theorem pack_drop_size (l : List Word) (k : ℕ) :
    (pack (l.drop k)).length ≤ (pack l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.drop_succ_cons,pack,push_length]
      exact (ih k).trans (by omega)

theorem packed_tail {m : ℕ} (v : Fin m → Word) (i : Fin m) :
    pack ((List.ofFn v).drop i.val) = push (v i) (pack ((List.ofFn v).drop (i.val+1))) := by
  rw [List.drop_eq_getElem_cons (by simp : i.val < (List.ofFn v).length)]
  simp [pack]

theorem Builds.lookup {v : (x : X) → Fin (n x) → Word} {i : (x : X) → Fin (n x)}
    (h : Builds ε ok enc (fun x => vector (v x)))
    (hi : Unary ε ok enc (fun x => (i x).val)) :
    Builds ε ok enc (fun x => v x (i x)) := by
  let f (x : X) (t : ℕ) := pack ((List.ofFn (v x)).drop t)
  have hb : Builds ε ok enc (fun x => f x (i x).val) := by
    apply Builds.scan f hi _ _ h.length (fun x k _ => pack_drop_size _ _)
    · exact h.congr (fun x => by simp [f,vector])
    · intro Y code a k hk _ _ hs
      let j (y : Y) := (⟨k y, (hk y).trans (i (a y)).isLt⟩ : Fin (n (a y)))
      have hd : Builds ε ok code
          (fun y => push (v (a y) (j y)) (f (a y) (k y+1))) :=
        hs.congr fun y => packed_tail _ (j y)
      exact hd.snd
  have hp : Builds ε ok enc
      (fun x => push (v x (i x)) (f x ((i x).val+1))) :=
    hb.congr fun x => packed_tail (v x) (i x)
  exact hp.fst

/-- Uniform element access for a square table with input-dependent order.
Auxiliary data can be present in the caller's input. -/
def Access {A : Type} [CommRing A] {d : ℕ} (ε : Bool) (ok : Answer → Prop)
    (enc : X → Word) (B : Frame d A) (M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) A) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i j : (y : Y) → Fin (n (a y))),
    Builds ε ok code (fun y => enc (a y)) →
    Unary ε ok code (fun y => (i y).val) → Unary ε ok code (fun y => (j y).val) →
    Element ε ok code B (fun y => M (a y) (i y) (j y))

variable {A : Type} [CommRing A] {d : ℕ} {B : Frame d A}
  {M N : (x : X) → Matrix (Fin (n x)) (Fin (n x)) A}

def serialize {m : ℕ} (B : Frame d A) (Z : Matrix (Fin m) (Fin m) A) :=
  vector fun i => vector fun j => write B (Z i j)

theorem Access.read {Y : Type} {code : Y → Word} (h : Access ε ok enc B M)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Access ε ok code B (fun y => M (a y)) :=
  fun b i j hb => h (fun z => a (b z)) i j (ha.read b hb)

theorem Access.build (hn : Unary ε ok enc n) (h : Access ε ok enc B M) :
    Builds ε ok enc (fun x => serialize B (M x)) := by
  let m := fun i : Range n => n i.1
  apply Builds.collect_vector (fun x i => vector fun j => write B (M x i j)) hn
  apply Builds.collect_vector (fun i j => write B (M i.1 i.2 j)) (hn.atBase n)
  exact (h (fun z : Range m => z.1.1) (fun z => z.1.2) (fun z => z.2)
    ((Builds.base enc n).atBase m) ((Unary.index enc n).atBase m) (Unary.index _ m)).build

theorem Access.parse (h : Builds ε ok enc (fun x => serialize B (M x))) :
    Access ε ok enc B M := by
  intro Y code a i j ha hi hj
  have hrow : Builds ε ok code (fun y => vector (fun l => write B (M (a y) (i y) l))) :=
    Builds.lookup (v := fun y k => vector fun l => write B (M (a y) k l))
      (i := i) (h.read a ha) hi
  exact Element.parse (Builds.lookup (i := j) (v := fun y l => write B (M (a y) (i y) l)) hrow hj)

end Holant.Oracle
