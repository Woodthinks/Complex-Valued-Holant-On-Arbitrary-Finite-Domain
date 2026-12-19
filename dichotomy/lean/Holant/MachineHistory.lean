import Holant.MachineDirection

/-!
# A first-order representation of cached programs

Each instruction consists of a sort name and a list of membership
certificates with optional scalar multipliers. Execution is a single
forward pass, transporting one row and one weight.
-/

set_option autoImplicit false
namespace Holant.Oracle.Evaluating
open Transitions ClassicalSum
variable {ι K : Type} {D : ι → Type}

abbrev TableAt (D : ι → Type) (K : Type) (i : ι) := List (Cache.Item D (D i) K)
abbrev Instruction (D : ι → Type) (K : Type) := Sigma (TableAt D K)
abbrev History (D : ι → Type) (K : Type) := List (Instruction D K)
abbrev Register (D : ι → Type) (K : Type) := History D K × Certificate D
abbrev Cursor (D : ι → Type) (K : Type) := Option (Row D × K)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable [Field K] [DecidableEq K]
variable (L : Learning.Catalog D)

def probe (a : Instruction D K) : ClassicalSum.Program (Row D) (Row D) K :=
  ClassicalSum.compile (Cache.tests L a.2) (fun x z => Function.update x a.1 z)

def code : History D K → ClassicalSum.Program (Row D) (Row D) K
  | [] => ClassicalSum.Program.identity _ _
  | a :: b => (probe L a).thenRun (code b)

def applyTo (P : ClassicalSum.Program (Row D) (Row D) K) (u : Cursor D K) : Cursor D K :=
  u.bind (fun v => (P.query v.1).map (fun y => (y.1,y.2 * v.2)))

def step (u : Cursor D K) (a : Instruction D K) : Cursor D K :=
  applyTo (probe L a) u

omit [DecidableEq K] in
theorem pass (b : History D K) (u : Cursor D K) :
    b.foldl (step L) u = applyTo (code L b) u := by
  induction b generalizing u with
  | nil =>
    cases u with
    | none => rfl
    | some v => simp [applyTo,code,ClassicalSum.Program.identity]
  | cons a b ih =>
    rw [List.foldl_cons,ih]
    cases u with
    | none => rfl
    | some v =>
      simp only [code,step,applyTo,ClassicalSum.Program.thenRun,Option.bind_some]
      cases (probe L a).query v.1 with
      | none => rfl
      | some w =>
        simp only [Option.map_some,Option.bind_some]
        cases (code L b).query w.1 <;> simp [mul_assoc]

omit [DecidableEq K] in
theorem pass_one (b : History D K) (v : Row D) :
    b.foldl (step L) (some (v,1)) = (code L b).query v := by
  rw [pass]
  simp [applyTo]

def decode (r : Register D K) : Cache D K := ⟨code L r.1,r.2⟩

variable (d : ℕ) (q : Search D) (f : Row D → K)

def append (r : Register D K) (i : ι) : Register D K :=
  let t := projected i (Learning.offline L r.2)
  let F := rows i ((code L r.1).run f)
  let a := Cache.items L d i t F
  (⟨i,a⟩::r.1,Learning.compile L d (unionQuery L.order L.values (L.values i) t F))

def build : List ι → Register D K
  | [] => ([],Learning.compile L d q)
  | i :: is => append L d f (build is) i

theorem decode_build (is : List ι) :
    decode L (build L d q f is) = ClassicalSum.compute L d q f is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [ClassicalSum.compute,← ih,build]; rfl

theorem rounds_length (s : Row D) (k : ℕ) (x : List (Row D)) :
    (Learning.rounds L d q s k x).length ≤ L.keys.length := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Learning.rounds]
    cases he : Learning.assess L d q s x with
    | error y => exact ih _
    | ok gs =>
      unfold Learning.assess at he
      dsimp only at he
      split at he
      · cases he; exact List.length_filterMap_le _ _
      · contradiction

theorem compile_length : (Learning.compile L d q).maps.length ≤ L.keys.length := by
  unfold Learning.compile
  cases q (Learning.emptyPins D) with
  | none => exact Nat.zero_le _
  | some _ => exact rounds_length _ _ _ _ _ _

end Holant.Oracle.Evaluating
