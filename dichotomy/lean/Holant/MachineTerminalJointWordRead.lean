import Holant.MachineTerminalJointLetters
import Holant.ListBook

/-! Read each incidence of a joint tensor word using its own head and
sector. Equal physical wires may occur at different incidences. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Oracle.Book Matrix
open scoped Classical

variable {H D I X : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)} {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q)

variable {Y : Type} {code : Y → Oracle.Word} (r : Y → X) (j : Fin b)
  (live : ∀ y,P (r y) j ≠ 0)
  (t : Shape I d) (shape : ∀ y,(A.books j).shape ⟨r y,live y⟩ = t)

def requestedDigit (z : Y → ShapeWord t) (y : Y) : Fin (Fintype.card D) :=
  (A.books j).wordLetter t ⟨⟨r y,live y⟩,shape y⟩ (z y)

/-- A single fixed shape and sector branch reads a local joint word.
The caller may choose a different branch at each input incidence. -/
theorem read_requestedDigit (z : Y → ShapeWord t)
    (hr : Computes code (fun y => enc (r y))) (hz : Tests code z) :
    Oracle.Book.Read code (fun _ => Book.fixed (Fin (Fintype.card D)))
      (A.requestedDigit r j live t shape z) := by
  let _ : Nonempty (Fin (Fintype.card D)) := ⟨⟨0,Fintype.card_pos⟩⟩
  let state (y : Y) : (A.books j).At t := ⟨⟨r y,live y⟩,shape y⟩
  have read := (A.books j).read_wordLetter t state z hr hz
  apply Book.fixed_read
  exact Known.finite fun a => (read.finite.eq (.const _ a.val)).iff
    (fun _ => Fin.ext_iff.symm)

theorem requestedDigit_carrier (z : Y → ShapeWord t) (y : Y) :
    A.requestedDigit r j live t shape z y =
      A.sectors.padLetter (r y) j
        (((A.books j).letters ⟨r y,live y⟩).symm
          (Equiv.cast (congrArg ShapeWord (shape y).symm) (z y))) := by
  exact (A.books j).wordLetter_eq t ⟨⟨r y,live y⟩,shape y⟩ (z y)

end Holant.Oracle.Chart.JointFrame.Aligned

namespace Holant.Oracle.Chart.JointFrame
open Oracle
open scoped Classical

variable {I Y : Type} [Fintype I] [DecidableEq I] {d : ℕ} {code : Y → Oracle.Word}

/-- A bounded dependent joint word is known once its shape and each
numeric digit can be read. -/
theorem known_shapeWord (s : Y → Shape I d) (z : ∀ y,ShapeWord (s y))
    (shape : Tests code s) (digit : ∀ i,Counts code (fun y => (z y i).val)) :
    Tests code (fun y => (⟨s y,z y⟩ : Σ t : Shape I d, ShapeWord t)) := by
  let s₀ : Shape I d := fun _ => ⟨0,Nat.zero_lt_succ _⟩
  let _ : Nonempty (Σ t : Shape I d, ShapeWord t) :=
    ⟨⟨s₀,fun _ => ⟨0,by simp [s₀]⟩⟩⟩
  apply Known.finite
  rintro ⟨t,v⟩
  have digits : Tests code (fun y => ∀ i,(z y i).val = (v i).val) :=
    Known.all fun i => (digit i).eq (.const _ (v i).val)
  apply ((shape.map (· = t)).and digits).iff
  intro y
  constructor
  · rintro ⟨eq,eqs⟩
    cases eq
    have same : z y = v := funext fun i => Fin.ext (eqs i)
    cases same
    rfl
  · intro eq
    cases eq
    exact ⟨rfl,fun _ => rfl⟩

end Holant.Oracle.Chart.JointFrame

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Oracle.Book Matrix
open scoped Classical

variable {H D I X Y : Type} [Fintype H] [Nonempty H]
  [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {code : Y → Oracle.Word}
  {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q)

/-- Each incidence has its own head, sector and tensor word. -/
def requestedWord (r : H → Y → X) (j : H → Fin b)
    (live : ∀ i y,P (r i y) (j i) ≠ 0) (t : H → Shape I d)
    (shape : ∀ i y,(A.books (j i)).shape ⟨r i y,live i y⟩ = t i)
    (z : ∀ i,Y → ShapeWord (t i)) (y : Y) (i : H) : Fin (Fintype.card D) :=
  A.requestedDigit (r i) (j i) (live i) (t i) (shape i) (z i) y

theorem read_requestedWord (r : H → Y → X) (j : H → Fin b)
    (live : ∀ i y,P (r i y) (j i) ≠ 0) (t : H → Shape I d)
    (shape : ∀ i y,(A.books (j i)).shape ⟨r i y,live i y⟩ = t i)
    (z : ∀ i,Y → ShapeWord (t i))
    (hr : ∀ i,Computes code (fun y => enc (r i y)))
    (hz : ∀ i,Tests code (z i)) :
    Oracle.Book.Read code (fun _ => Book.functions (Book.fixed H)
      (fun _ => Book.fixed (Fin (Fintype.card D))))
      (A.requestedWord r j live t shape z) := by
  apply Book.tabulate (Book.list_fixed H code)
  intro Z src q i hq hi
  exact (Oracle.Book.known hi).branch
    (fun k y => (Book.fixed (Fin (Fintype.card D))).name
      (A.requestedDigit (r k) (j k) (live k) (t k) (shape k) (z k) (q y)))
    (fun k => (A.read_requestedDigit (r k) (j k) (live k) (t k) (shape k)
      (z k) (hr k) (hz k)).read q hq)

end Holant.Oracle.Chart.JointFrame.Aligned

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Matrix
open scoped Classical

variable {D I X : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)} {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q)

def selectedShape (x : X) (j : Fin b) (live : P x j ≠ 0) : Shape I d :=
  (A.books j).shape ⟨x,live⟩

/-- The sector ordinal and the stored finite shape select the same
joint-word type on every input. -/
theorem read_selectedShape {Y : Type} {code : Y → Oracle.Word} (r : Y → X) (j : Y → Fin b)
    (live : ∀ y,P (r y) (j y) ≠ 0)
    (hr : Computes code (fun y => enc (r y)))
    (hj : Tape code (fun _ => Tape.number (n := b)) j) :
    Tests code (fun y => A.selectedShape (r y) (j y) (live y)) := by
  let _ : Nonempty (Shape I d) := ⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩⟩
  apply Known.finite
  intro t
  have each (i : Fin b) : Tests code
      (fun y => j y = i → A.selectedShape (r y) (j y) (live y) = t) := by
    have test : Tests code (fun y => j y = i) :=
      (hj.finite.eq (.const _ i.val)).iff (fun _ => Fin.ext_iff.symm)
    apply Known.cases (fun y => j y = i) test
    · let state (y : {y // j y = i}) : Book.Active (fun x => P x i) :=
        ⟨r y.val,by simpa only [← y.property] using live y.val⟩
      have h := ((A.books i).known.read state (hr.read Subtype.val (.identity _))).map (· = t)
      apply h.iff
      · rintro ⟨y,eq⟩
        subst i
        simp only [selectedShape,state,true_implies]
    · exact (Known.const _ True).iff (fun y => by simp [y.property])
  exact (Known.all each).iff fun y => ⟨fun h => h (j y) rfl,fun h i _ => h⟩

end Holant.Oracle.Chart.JointFrame.Aligned

namespace Holant.Oracle.Chart.JointFrame.Aligned
open Oracle Oracle.Book Matrix
open scoped Classical

variable {D I X Y : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {d b : ℕ} {enc : X → Oracle.Word} {code : Y → Oracle.Word}
  {K : X → Type} [∀ x,Field (K x)] {e : Index K}
  {P : ∀ x,Fin b → Matrix D D (K x)}
  {Q : ∀ x,Fin b → I → Matrix (D × D) (D × D) (K x)}
  (A : Aligned d enc e P Q)

/-- The shape and word may both be chosen from the current input. -/
def dynamicDigit (r : Y → X) (j : Y → Fin b) (live : ∀ y,P (r y) (j y) ≠ 0)
    (z : Y → Σ t : Shape I d, ShapeWord t)
    (shape : ∀ y,(A.books (j y)).shape ⟨r y,live y⟩ = (z y).1) (y : Y) :
    Fin (Fintype.card D) :=
  (A.books (j y)).wordLetter (z y).1 ⟨⟨r y,live y⟩,shape y⟩ (z y).2

theorem read_dynamicDigit (r : Y → X) (j : Y → Fin b) (live : ∀ y,P (r y) (j y) ≠ 0)
    (z : Y → Σ t : Shape I d, ShapeWord t)
    (shape : ∀ y,(A.books (j y)).shape ⟨r y,live y⟩ = (z y).1)
    (hr : Computes code (fun y => enc (r y))) (hj : Tests code j) (hz : Tests code z) :
    Oracle.Book.Read code (fun _ => Book.fixed (Fin (Fintype.card D))) (A.dynamicDigit r j live z shape) := by
  apply (hj.map₂ hz Prod.mk).casesOn
  rintro ⟨k,u⟩
  let r' (y : {y // (j y,z y) = (k,u)}) := r y.val
  have live' (y : {y // (j y,z y) = (k,u)}) : P (r' y) k ≠ 0 := by
    obtain ⟨y,hy⟩ := y
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
    exact live y
  have shape' (y : {y // (j y,z y) = (k,u)}) :
      (A.books k).shape ⟨r' y,live' y⟩ = u.1 := by
    obtain ⟨y,hy⟩ := y
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
    exact shape y
  have read := A.read_requestedDigit r' k live' u.1 shape' (fun _ => u.2)
    (hr.read Subtype.val (.identity _)) (Known.const _ u.2)
  apply read.cong
  rintro ⟨y,hy⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
  rfl

/-- Tabulate the changing local port book, selecting a separate head,
sector and shape-word at each incidence. -/
theorem read_dynamicWord {U : Y → Type} (ports : ∀ y,Oracle.Book (U y))
    (head : ∀ y,U y → X) (sector : ∀ y,U y → Fin b)
    (live : ∀ y i,P (head y i) (sector y i) ≠ 0)
    (word : ∀ y,U y → Σ t : Shape I d, ShapeWord t)
    (shape : ∀ y i,(A.books (sector y i)).shape ⟨head y i,live y i⟩ = (word y i).1)
    (listed : Listable code ports)
    (headRead : ∀ {Z : Type} {src : Z → Oracle.Word} (r : Z → Y) (i : ∀ z,U (r z)),
      Computes src (fun z => code (r z)) → Oracle.Book.Read src (fun z => ports (r z)) i →
      Computes src (fun z => enc (head (r z) (i z))))
    (sectorRead : ∀ {Z : Type} {src : Z → Oracle.Word} (r : Z → Y) (i : ∀ z,U (r z)),
      Computes src (fun z => code (r z)) → Oracle.Book.Read src (fun z => ports (r z)) i →
      Tests src (fun z => sector (r z) (i z)))
    (wordRead : ∀ {Z : Type} {src : Z → Oracle.Word} (r : Z → Y) (i : ∀ z,U (r z)),
      Computes src (fun z => code (r z)) → Oracle.Book.Read src (fun z => ports (r z)) i →
      Tests src (fun z => word (r z) (i z))) :
    Oracle.Book.Read code (fun y => Book.functions (ports y) (fun _ => Book.fixed (Fin (Fintype.card D))))
      (fun y i => A.dynamicDigit (head y) (sector y) (live y) (word y) (shape y) i) := by
  apply Book.tabulate listed
  intro Z src r i hr hi
  exact A.read_dynamicDigit (fun z => head (r z) (i z)) (fun z => sector (r z) (i z))
    (fun z => live (r z) (i z)) (fun z => word (r z) (i z))
    (fun z => shape (r z) (i z)) (headRead r i hr hi) (sectorRead r i hr hi) (wordRead r i hr hi)

end Holant.Oracle.Chart.JointFrame.Aligned
