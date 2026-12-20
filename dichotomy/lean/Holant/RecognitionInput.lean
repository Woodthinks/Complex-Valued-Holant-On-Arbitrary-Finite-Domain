import Holant.MachineTape
import Holant.MachineInteger

/-! Dense signed coordinates for a variable number field. The basis
dimension is unary. The common denominator, unit coordinates, structure
constants and input coordinates each use signed binary integers. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Recognition
open Encoding

structure Tables (ι : Type) where
  n : ℕ
  denom : ℤ
  unit : Fin n → ℤ
  prod : Fin n → Fin n → Fin n → ℤ
  coord : ι → Fin n → ℤ

variable {ι X Y : Type}

private def vecWord {n : ℕ} (u : Fin n → ℤ) : Word :=
  vector fun i => integer (u i)

private def cubeWord {n : ℕ} (f : Fin n → Fin n → Fin n → ℤ) : Word :=
  vector fun i => vector fun j => vecWord (f i j)

/-- The positions of the fixed input coordinates use the same ordering
for all basis dimensions. -/
def Tables.word [Fintype ι] (t : Tables ι) : Word :=
  push (unary t.n) (push (integer t.denom) (push (vecWord t.unit)
    (push (cubeWord t.prod)
      (vector fun i => vecWord (t.coord ((Fintype.equivFin ι).symm i))))))

def ReadVec (enc : X → Word) {n : X → ℕ} (u : ∀ x, Fin (n x) → ℤ) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i : ∀ y, Fin (n (a y))),
    Computes code (fun y => enc (a y)) → Counts code (fun y => (i y).val) →
    Signed false (fun _ => True) code (fun y => u (a y) (i y))

def ReadCube (enc : X → Word) {n : X → ℕ}
    (f : ∀ x, Fin (n x) → Fin (n x) → Fin (n x) → ℤ) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i j k : ∀ y, Fin (n (a y))),
    Computes code (fun y => enc (a y)) →
    Counts code (fun y => (i y).val) → Counts code (fun y => (j y).val) →
    Counts code (fun y => (k y).val) →
    Signed false (fun _ => True) code (fun y => f (a y) (i y) (j y) (k y))

structure Access (enc : X → Word) (t : X → Tables ι) : Prop where
  clock : Counts enc (fun x => (t x).n)
  denom : Signed false (fun _ => True) enc (fun x => (t x).denom)
  unit : ReadVec enc (n := fun x => (t x).n) (fun x => (t x).unit)
  prod : ReadCube enc (n := fun x => (t x).n) (fun x => (t x).prod)
  coord : ∀ i, ReadVec enc (n := fun x => (t x).n) (fun x => (t x).coord i)

variable {enc : X → Word} {code : Y → Word} {n : X → ℕ}

theorem ReadVec.read {u : ∀ x, Fin (n x) → ℤ} (h : ReadVec enc u)
    (a : Y → X) (ha : Computes code (fun y => enc (a y))) :
    ReadVec code (n := fun y => n (a y)) (fun y => u (a y)) := by
  intro Z input b i hb hi
  exact h (a ∘ b) i (ha.read b hb) hi

theorem ReadCube.read {f : ∀ x, Fin (n x) → Fin (n x) → Fin (n x) → ℤ}
    (h : ReadCube enc f) (a : Y → X) (ha : Computes code (fun y => enc (a y))) :
    ReadCube code (n := fun y => n (a y)) (fun y => f (a y)) := by
  intro Z input b i j k hb hi hj hk
  exact h (a ∘ b) i j k (ha.read b hb) hi hj hk

theorem Access.read {t : X → Tables ι} (h : Access enc t)
    (a : Y → X) (ha : Computes code (fun y => enc (a y))) :
    Access code (fun y => t (a y)) where
  clock := h.clock.read a ha
  denom := h.denom.read a ha
  unit := by
    intro Z input b j hb hj
    exact h.unit (a ∘ b) j (ha.read b hb) hj
  prod := by
    intro Z input b i j k hb hi hj hk
    exact h.prod (a ∘ b) i j k (ha.read b hb) hi hj hk
  coord i := by
    intro Z input b j hb hj
    exact h.coord i (a ∘ b) j (ha.read b hb) hj

private theorem read_vec {u : ∀ x, Fin (n x) → ℤ}
    (h : Computes enc (fun x => vecWord (u x))) : ReadVec enc u := by
  intro Z input a i ha hi
  exact Signed.integer_read ((h.read a ha).atPosition
    (fun y j => integer (u (a y) j)) i hi)

private theorem read_cube {f : ∀ x, Fin (n x) → Fin (n x) → Fin (n x) → ℤ}
    (h : Computes enc (fun x => cubeWord (f x))) : ReadCube enc f := by
  intro Z input a i j k ha hi hj hk
  have plane := (h.read a ha).atPosition
    (fun y r => vector fun s => vecWord (f (a y) r s)) i hi
  have row := plane.atPosition (fun y s => vecWord (f (a y) (i y) s)) j hj
  exact Signed.integer_read (row.atPosition
    (fun y v => integer (f (a y) (i y) (j y) v)) k hk)

theorem access_of_word [Fintype ι] (t : X → Tables ι)
    (h : Computes enc (fun x => (t x).word)) : Access enc t := by
  unfold Tables.word at h
  refine ⟨h.fst,Signed.integer_read h.snd.fst,read_vec h.snd.snd.fst,
    read_cube h.snd.snd.snd.fst,fun i => ?_⟩
  apply read_vec
  exact (Index.fixed X ι).lookup (f := fun x j => vecWord ((t x).coord j))
    (v := fun _ => i) h.snd.snd.snd.snd (Unary.const _ (Fintype.equivFin ι i).val)

theorem access [Fintype ι] (t : X → Tables ι) : Access (fun x => (t x).word) t :=
  access_of_word t (Builds.identity _)

end Holant.Oracle.Recognition
