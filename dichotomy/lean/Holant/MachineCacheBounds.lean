import Holant.MachineData

/-! Size of compiled elimination programs. The field dimension is
allowed to vary; the sort width is the fixed exponent. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum Evaluating

namespace Schema
variable (S : Schema)
abbrev supportSize (d : ℕ) := S.certSize d S.L.keys.length
def classSize (d n : ℕ) := fieldSize (S.supportSize d) (fieldSize d n + 1)
def opSize (d n : ℕ) := fieldSize (Tape.array S.name S.L.indices).length
  (recordsSize (n^d) (S.classSize d n))
def codeSize (d n k : ℕ) := fieldSize (recordsSize k (S.opSize d n)) (S.supportSize d)

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {d n : ℕ} (h : S.width d) (b : K → Word)
variable (hb : ∀ z, (b z).length ≤ n) (hn : Fintype.card K = n)

include h in
theorem support_bound (m : ℕ) (q : Search S.D) :
    (S.cert (Learning.compile S.L m q)).length ≤ S.supportSize d :=
  S.cert_bound h _ (compile_length _ _ _)

omit [Field K] [DecidableEq K] [Fintype K] in
include h hb in
theorem class_bound (m : ℕ) (i : S.I) (q : Search S.D) (w : Option (S.D i × K)) :
    (S.item b i (Learning.compile S.L m q,w)).length ≤ S.classSize d n := by
  rw [item,Tape.pair,push_length,classSize,fieldSize]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (S.support_bound h _ _)) _)
  cases w with
  | none => exact Nat.zero_le _
  | some v =>
    apply Nat.succ_le_succ
    rw [Tape.pair,push_length,fieldSize]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((h i).2 _)) _) (hb _)

include h hb hn

theorem op_bound (m : ℕ) (i : S.I) (q : Search S.D) (F : Row S.D → S.D i → K) :
    (S.instr b ⟨i,Cache.items S.L m i q F⟩).length ≤ S.opSize d n := by
  rw [instr,push_length,opSize,fieldSize]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Tape.array_entry _ (S.L.complete i))) _)
  apply Tape.array_bound
  · rw [Cache.items,List.length_map]
    apply (Sweep.length _ _ _ _ _).trans
    rw [Fintype.card_fun,← hn]
    exact Nat.pow_le_pow_right Fintype.card_pos (S.letters_le h _)
  · intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact S.class_bound h b hb _ _ _ _

theorem program_bound (m : ℕ) (q : Search S.D) (f : Row S.D → K) (is : List S.I) :
    let r := build S.L m q f is
    r.1.length = is.length ∧ (S.cert r.2).length ≤ S.supportSize d ∧
      ∀ z ∈ r.1, (S.instr b z).length ≤ S.opSize d n := by
  induction is with
  | nil => exact ⟨rfl,S.support_bound h _ _,fun _ he => by contradiction⟩
  | cons i is ih =>
    rw [build,Evaluating.append]
    refine ⟨congrArg Nat.succ ih.1,S.support_bound h _ _,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact S.op_bound h b hb hn _ _ _ _
    · exact ih.2.2 _ hz

theorem build_bound (m : ℕ) (q : Search S.D) (f : Row S.D → K)
    {is : List S.I} {k : ℕ} (len : is.length ≤ k) :
    (S.reg b (build S.L m q f is)).length ≤ S.codeSize d n k := by
  obtain ⟨h1,h2,h3⟩ := S.program_bound h b hb hn m q f is
  rw [reg,Tape.pair,push_length,codeSize,fieldSize]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Tape.array_bound _ _ (h1.le.trans len) h3)) _) h2

end Schema

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
theorem Catalogued.codeSize (g : Catalogued enc S d) {n k : X → ℕ} (hn : Counts enc n) (hk : Counts enc k) :
    PolyCost (fun x => (enc x).length) (fun x => (S x).codeSize d (n x) (k x)) := by
  have c := g.certSize g.keys.count.size
  have a := c.field (((PolyCost.const _ d).field hn.size).add (.const _ 1))
  have t := g.indices.build.length.field ((hn.pow d).size.array a)
  exact (hk.size.array t).field c

end Holant.Oracle
