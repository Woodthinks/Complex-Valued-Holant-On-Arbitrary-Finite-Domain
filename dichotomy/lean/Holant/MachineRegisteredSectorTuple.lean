import Holant.ClassicalSectorTuple
import Holant.MachineRegisteredNaming
import Holant.MachineRegisteredWeighted
import Holant.MachineDivision

/-! Register names whose physical letter is a tuple of sector line
registers. Decoding a valid name recovers the selected packet letter
and certifies the default values in every other sector. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.RegisteredReset
open Pauli.Display.SectorTuple
open scoped Classical

variable {W J : Type} [Fintype J] [DecidableEq J]
  {T : J → Type} [∀ j,Fintype (T j)] [∀ j,DecidableEq (T j)]
  {A : ∀ j,T j → Type} [∀ j t,Fintype (A j t)]
  (row : W ≃ (∀ j t,A j t)) (tag : ∀ j,T j) (default : ∀ j t,A j t)

/-- Each wire may have a different set of sectors and a different alphabet
in each sector. An arbitrary numbering of whole rows is allowed. -/
def ofTuple : RegisteredReset W where
  Selected := ∀ j,A j (tag j)
  Spectator := ∀ j,∀ k : {k : T j // k ≠ tag j},A j k.val
  split := row.trans {
    toFun x := (fun j => x j (tag j),fun j k => x j k.val)
    invFun p j := (Equiv.piSplitAt (tag j) (A j)).symm (p.1 j,p.2 j)
    left_inv x := by
      funext j
      exact (Equiv.piSplitAt (tag j) (A j)).symm_apply_apply (x j)
    right_inv p := by
      apply Prod.ext
      · funext j
        exact congrArg Prod.fst ((Equiv.piSplitAt (tag j) (A j)).apply_symm_apply
          (p.1 j,p.2 j))
      · funext j k
        exact congrFun (congrArg Prod.snd ((Equiv.piSplitAt (tag j) (A j)).apply_symm_apply
          (p.1 j,p.2 j))) k }
  blank := fun j k => default j k.val

theorem ofTuple_fixed (w : W) :
    (ofTuple row tag default).reset w = w ↔ ∀ j,valid (default j) (tag j) (row w j) := by
  rw [reset_iff]
  change (fun j (k : {k : T j // k ≠ tag j}) => row w j k.val) =
    (fun j (k : {k : T j // k ≠ tag j}) => default j k.val) ↔ _
  exact ⟨fun h j k ne => congrFun (congrFun h j) ⟨k,ne⟩,
    fun h => funext fun j => funext fun k => h j k.val k.property⟩

theorem ofTuple_selected (w : W) (j : J) :
    row ((ofTuple row tag default).reset w) j (tag j) = row w j (tag j) := by
  let R := ofTuple row tag default
  have h := R.split.apply_symm_apply ((R.split w).1,R.blank)
  exact congrFun (congrArg Prod.fst h) j

theorem ofTuple_cell (w : W) (j : J) :
    row ((ofTuple row tag default).reset w) j =
      Function.update (default j) (tag j) (row w j (tag j)) := by
  let R := ofTuple row tag default
  have h := (ofTuple_fixed row tag default (R.reset w)).mp (R.reset_idempotent w) j
  have e := valid_eq_update _ _ _ h
  rw [ofTuple_selected] at e
  exact e.symm

/-- With per-wire numberings the correction at one wire is computed from
that wire's original letter and tag alone. -/
theorem ofTuple_letter {D : J → Type} (e : ∀ j,D j ≃ (∀ t,A j t))
    (w : ∀ j,D j) (j : J) :
    (ofTuple (Equiv.piCongrRight e) tag default).reset w j =
      (e j).symm (Function.update (default j) (tag j) (e j (w j) (tag j))) :=
  (e j).eq_symm_apply.mpr (ofTuple_cell (Equiv.piCongrRight e) tag default w j)

/-- A finite controller may select a permutation or a many-to-one map of
an ordinal alphabet whose size itself depends on the controller. -/
theorem readLookup {X S : Type} {enc : X → Word} (size : S → ℕ)
    (positive : ∀ s,0 < size s) (table : ∀ s,Fin (size s) → Fin (size s))
    (key : X → S) (u : ∀ x,Fin (size (key x))) (known : Tests enc key)
    (read : Tape enc (fun x => Tape.number (n := size (key x))) u) :
    Tape enc (fun x => Tape.number (n := size (key x))) (fun x => table (key x) (u x)) := by
  have same (a b : S) (e : a = b) (i : Fin (size a)) :
      Tape.number (table b (Fin.cast (congrArg size e) i)) = Tape.number (table a i) := by
    subst b
    rfl
  apply known.casesOn
  intro k
  let _ : NeZero (size k) := ⟨(positive k).ne'⟩
  let v (x : {x // key x = k}) := Fin.cast (congrArg size x.property) (u x.val)
  have h : Tests (fun x : {x // key x = k} => enc x.val) v :=
    Unary.asFin (f := v) (read.finite.pullback Subtype.val)
  exact (h.output (fun i => Tape.number (table k i))).congr
    (fun x => same _ _ x.property (u x.val))

namespace Ordinal

/-- A positive number of names at each sector, recorded by its predecessor.
Zero is the fixed blank in every component. -/
abbrev Sizes (n m : ℕ) := Fin n → Fin m

variable {n m : ℕ}

abbrev Labels (s : Sizes n m) := ∀ k,Fin ((s k).val + 1)
abbrev size (s : Sizes n m) := Fintype.card (Labels s)
abbrev Letter (s : Sizes n m) := Fin (size s)

def number (s : Sizes n m) : Letter s ≃ Labels s := (Fintype.equivFin (Labels s)).symm
def blank (s : Sizes n m) : Labels s := fun _ => 0

theorem positive (s : Sizes n m) : 0 < size s :=
  Fintype.card_pos_iff.mpr ⟨blank s⟩

theorem bound (s : Sizes n m) : size s ≤ m ^ n := by
  unfold size Labels
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : Fin n,m := Finset.prod_le_prod (fun k _ => by
      rw [Fintype.card_fin]
      exact (s k).isLt)
    _ = _ := by simp

def clear (s : Sizes n m) (t : Fin n) (a : Letter s) : Letter s :=
  (number s).symm (Function.update (blank s) t (number s a t))

def reset {I : Type} [Fintype I] [DecidableEq I] (s : I → Sizes n m) (t : I → Fin n) :
    RegisteredReset (∀ i,Letter (s i)) :=
  ofTuple (Equiv.piCongrRight (fun i => number (s i))) t (fun i => blank (s i))

theorem cell {I : Type} [Fintype I] [DecidableEq I] (s : I → Sizes n m) (t : I → Fin n)
    (u : ∀ i,Letter (s i)) (i : I) :
    (reset s t).reset u i = clear (s i) (t i) (u i) :=
  ofTuple_letter t (fun j => blank (s j)) (fun j => number (s j)) u i

variable {X : Type} {enc : X → Word} [NeZero m]

theorem sizes_known (s : X → Sizes n m)
    (counts : ∀ k,Counts enc (fun x => (s x k).val + 1)) : Tests enc s := by
  apply Known.finite
  intro t
  have test (k : Fin n) : Tests enc (fun x => s x k = t k) := by
    apply ((counts k).eq (.const _ ((t k).val + 1))).iff
    intro x
    rw [Nat.add_right_cancel_iff,Fin.ext_iff]
  exact (Known.all test).iff fun _ => funext_iff.symm

/-- Only the sector, the component sizes and one input letter are read.
No other line letter and no field inverse are needed. -/
theorem read_cell {I : X → Type} [∀ x,Fintype (I x)] [∀ x,DecidableEq (I x)]
    (s : ∀ x,I x → Sizes n m) (t : ∀ x,I x → Fin n)
    (u : ∀ x,∀ i,Letter (s x i)) (i : ∀ x,I x)
    (counts : ∀ k,Counts enc (fun x => (s x (i x) k).val + 1))
    (selected : Tests enc (fun x => t x (i x)))
    (read : Tape enc (fun x => Tape.number (n := size (s x (i x)))) (fun x => u x (i x))) :
    Tape enc (fun x => Tape.number (n := size (s x (i x))))
      (fun x => (reset (s x) (t x)).reset (u x) (i x)) := by
  have key := (sizes_known (fun x => s x (i x)) counts).map₂ selected Prod.mk
  have table := readLookup (fun p : Sizes n m × Fin n => size p.1)
    (fun p => positive p.1) (fun p => clear p.1 p.2) (fun x => (s x (i x),t x (i x)))
    (fun x => u x (i x)) key read
  exact table.cong fun x => (cell (s x) (t x) (u x) (i x)).symm

end Ordinal
end Holant.Oracle.RegisteredReset

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open ClassicalSum Pauli.Display.SectorTuple
open scoped Classical

variable {K J : Type} [Field K] [DecidableEq J]
  {T : J → Type} [∀ j,Fintype (T j)] [∀ j,DecidableEq (T j)]
  {A : ∀ j,T j → Type} [∀ j t,Fintype (A j t)]
  {d b : ℕ} (R : Register K) (place : Fin R.n ↪ J)
  (sector : ∀ i,T (place i)) (default : ∀ j t,A j t)
  (packet : ∀ i,R.G i × R.B i ↪ A (place i) (sector i))
  (hd : ∀ i,Fintype.card (R.G i) ≤ d)
  (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)

def tupleLetter (i : Fin R.n) : R.G i × R.B i ↪ (∀ t,A (place i) t) :=
  (packet i).trans (embeddingAt (default (place i)) (sector i))

def tupleNaming : R.Naming (∀ j t,A j t) d b :=
  R.physicalNaming place (tupleLetter R place sector default packet) default hd hb

omit [DecidableEq J] [∀ j,Fintype (T j)] [∀ j t,Fintype (A j t)] in
theorem tupleNaming_selected (z : Label R.G R.B) (i : Fin R.n) :
    (tupleNaming R place sector default packet hd hb).encode z (place i) (sector i) = packet i (z i) := by
  rw [tupleNaming,R.physicalNaming_at]
  exact embeddingAt_selected (default (place i)) (sector i) (packet i (z i))

omit [DecidableEq J] [∀ j,Fintype (T j)] [∀ j t,Fintype (A j t)] in
theorem tupleNaming_valid (z : Label R.G R.B) (i : Fin R.n) :
    valid (default (place i)) (sector i)
      ((tupleNaming R place sector default packet hd hb).encode z (place i)) := by
  rw [tupleNaming,R.physicalNaming_at]
  exact valid_update (default (place i)) (sector i) (packet i (z i))

omit [DecidableEq J] [∀ j,Fintype (T j)] [∀ j t,Fintype (A j t)] in
theorem tupleNaming_decoded (row : ∀ j t,A j t) (z : Label R.G R.B)
    (decoded : (tupleNaming R place sector default packet hd hb).decode row = some z) :
    ∀ i,valid (default (place i)) (sector i) (row (place i)) ∧
      row (place i) (sector i) = packet i (z i) := by
  have eq : row = (tupleNaming R place sector default packet hd hb).encode z :=
    ((tupleNaming R place sector default packet hd hb).inverse row z).mp decoded
  intro i
  rw [eq]
  exact ⟨tupleNaming_valid R place sector default packet hd hb z i,
    tupleNaming_selected R place sector default packet hd hb z i⟩

open Oracle.RegisteredReset

theorem tupleNaming_fixed [Fintype J] (tag : ∀ j,T j)
    (agree : ∀ i,tag (place i) = sector i) (z : Label R.G R.B) :
    (ofTuple (Equiv.refl _) tag default).reset
      ((tupleNaming R place sector default packet hd hb).encode z) =
      (tupleNaming R place sector default packet hd hb).encode z := by
  rw [ofTuple_fixed]
  intro j
  by_cases h : j ∈ Set.range place
  · obtain ⟨i,rfl⟩ := h
    rw [agree i]
    exact tupleNaming_valid R place sector default packet hd hb z i
  · simp only [Equiv.refl_apply,tupleNaming,R.physicalNaming_outside _ _ _ _ _ _ j h]
    exact fun _ _ => rfl

end Holant.Quadratic.Mixed.WeylNetwork.Register
