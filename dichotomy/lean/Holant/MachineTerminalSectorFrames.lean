import Holant.MachineTerminalFrames
import Holant.MachineTerminalHeadData

/-! Search only the head sector matrices for their rectangular frames.
Bounded padding permits a uniform local coefficient reader. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
open Matrix
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {L : X → Type} [∀ x, Field (L x)]
  {e : Index L} {b : ℕ}

abbrev SectorCarrier {n : ℕ} (size : Fin (n+1)) := Fin size.val × Unit

structure SectorFrames (enc : X → Word) (e : Index L)
    (P : ∀ x, Fin b → Matrix D D (L x)) where
  size : X → Fin b → Fin (Fintype.card D + 1)
  U : ∀ x j, Matrix D (SectorCarrier (size x j)) (L x)
  V : ∀ x j, Matrix (SectorCarrier (size x j)) D (L x)
  readSize : ∀ j, Tests enc (fun x => size x j)
  readU : ∀ j r, MatRead (fun x : {x // size x j = r} => enc x.val) (e.pull Subtype.val)
    (fun x => (U x.val j).submatrix id (Equiv.cast (congrArg SectorCarrier x.property.symm)))
  readV : ∀ j r, MatRead (fun x : {x // size x j = r} => enc x.val) (e.pull Subtype.val)
    (fun x => (V x.val j).submatrix (Equiv.cast (congrArg SectorCarrier x.property.symm)) id)
  projection : ∀ x j, U x j * V x j = P x j
  inverse : ∀ x j, V x j * U x j = 1

namespace SectorFrames

variable {P : ∀ x, Fin b → Matrix D D (L x)}

theorem recover (ops : e.RingOps false (fun _ => True) enc)
    (read : ∀ j, MatRead enc e (fun x => P x j)) (padded : ∀ x,Cut.Padded (P x)) :
    Nonempty (SectorFrames enc e P) := by
  classical
  choose size U V readSize readU readV eq using fun j =>
    idempotent_frame_read ops (read j) (fun x => (padded x).idem j)
  exact ⟨⟨fun x j => size j x,fun x j => U j x,fun x j => V j x,
    readSize,readU,readV,fun x j => (eq j x).2.1,fun x j => (eq j x).2.2⟩⟩

variable (F : SectorFrames enc e P)

def read {Y : Type} {code : Y → Word} (a : Y → X) (ha : Computes code (fun y => enc (a y))) :
    SectorFrames code (e.pull a) (fun y => P (a y)) where
  size := F.size ∘ a
  U y := F.U (a y)
  V y := F.V (a y)
  readSize j := (F.readSize j).read a ha
  readU j r := (F.readU j r).read (fun y : {y : Y // F.size (a y) j = r} => ⟨a y.val,y.property⟩) (ha.read Subtype.val (.identity _))
  readV j r := (F.readV j r).read (fun y : {y : Y // F.size (a y) j = r} => ⟨a y.val,y.property⟩) (ha.read Subtype.val (.identity _))
  projection y := F.projection (a y)
  inverse y := F.inverse (a y)

def paddedU (x : X) (j : Fin b) : Matrix D (Fin (Fintype.card D)) (L x) :=
  fun a i => if h : i.val < (F.size x j).val then F.U x j a (⟨i.val,h⟩,()) else 0

def paddedV (x : X) (j : Fin b) : Matrix (Fin (Fintype.card D)) D (L x) :=
  fun i a => if h : i.val < (F.size x j).val then F.V x j (⟨i.val,h⟩,()) a else 0

def padLetter (x : X) (j : Fin b) : SectorCarrier (F.size x j) ↪ Fin (Fintype.card D) where
  toFun i := Fin.castLE (Nat.le_of_lt_succ (F.size x j).isLt) i.1
  inj' := by
    rintro ⟨i,⟨⟩⟩ ⟨k,⟨⟩⟩ eq
    exact congrArg (fun j => (j,())) (Fin.ext (congrArg (Fin.val (n := Fintype.card D)) eq))

theorem paddedU_entry (x : X) (j : Fin b) (a : D) (i : SectorCarrier (F.size x j)) :
    F.paddedU x j a (F.padLetter x j i) = F.U x j a i := by
  rcases i with ⟨i,⟨⟩⟩
  change (if h : i.val < (F.size x j).val then F.U x j a (⟨i.val,h⟩,()) else 0) = F.U x j a (i,())
  rw [dite_eq_left i.isLt]

theorem paddedV_entry (x : X) (j : Fin b) (a : D) (i : SectorCarrier (F.size x j)) :
    F.paddedV x j (F.padLetter x j i) a = F.V x j i a := by
  rcases i with ⟨i,⟨⟩⟩
  change (if h : i.val < (F.size x j).val then F.V x j (⟨i.val,h⟩,()) a else 0) = F.V x j (i,()) a
  rw [dite_eq_left i.isLt]

variable (ops : e.RingOps false (fun _ => True) enc)
include ops

theorem read_paddedU (j : Fin b) : MatRead enc e (fun x => F.paddedU x j) := by
  intro a i
  apply (F.readSize j).casesOn
  intro r
  by_cases h : i.val < r.val
  · refine (F.readU j r a (⟨i.val,h⟩,())).cong ?_
    rintro ⟨x,hx⟩
    subst r
    simp [paddedU,h]
  · refine (ops.zero.read Subtype.val (.identity _)).cong ?_
    rintro ⟨x,hx⟩
    subst r
    simp [paddedU,h]

theorem read_paddedV (j : Fin b) : MatRead enc e (fun x => F.paddedV x j) := by
  intro i a
  apply (F.readSize j).casesOn
  intro r
  by_cases h : i.val < r.val
  · refine (F.readV j r (⟨i.val,h⟩,()) a).cong ?_
    rintro ⟨x,hx⟩
    subst r
    simp [paddedV,h]
  · refine (ops.zero.read Subtype.val (.identity _)).cong ?_
    rintro ⟨x,hx⟩
    subst r
    simp [paddedV,h]

theorem read_selected {s : X → Fin b} (sector : Tests enc s) :
    MatRead enc e (fun x => F.paddedU x (s x)) ∧ MatRead enc e (fun x => F.paddedV x (s x)) := by
  refine ⟨fun a i => ?_,fun i a => ?_⟩
  · exact sector.branch (fun j x => Encoding.unary (e.slot x (F.paddedU x j a i)).val)
      (fun j => F.read_paddedU ops j a i)
  · exact sector.branch (fun j x => Encoding.unary (e.slot x (F.paddedV x j i a)).val)
      (fun j => F.read_paddedV ops j i a)

end SectorFrames
end Holant.Oracle.Chart

namespace Holant.Oracle.Chart.SectorFrames
open Matrix
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {K L : X → Type}
  [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} {f : Index L} {b : ℕ}
  {P : ∀ x,Fin b → Matrix D D (K x)}
  (F : SectorFrames enc e P)

/-- Preserve the chosen coordinates when the scalar machine passes to a
larger field. The transported frames still read the same head projectors. -/
def extend (extension : Extension.Indexed enc e f) :
    SectorFrames enc f (fun x j => (P x j).map (algebraMap (K x) (L x))) where
  size := F.size
  U x j := (F.U x j).map (algebraMap (K x) (L x))
  V x j := (F.V x j).map (algebraMap (K x) (L x))
  readSize := F.readSize
  readU j r a c :=
    (extension.read Subtype.val (.identity _)).embed id _ (.identity _) (F.readU j r a c)
  readV j r a c :=
    (extension.read Subtype.val (.identity _)).embed id _ (.identity _) (F.readV j r a c)
  projection x j := by
    rw [← Matrix.map_mul,F.projection]
  inverse x j := by
    rw [← Matrix.map_mul,F.inverse,Matrix.map_one]
    · exact map_zero _
    · exact map_one _

end Holant.Oracle.Chart.SectorFrames
