import Holant.Oracle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Compiling a finite-state evaluator

A Moore machine reads its input from left to right. Each input bit costs a
test and a pop. One more test detects the end. The answer is written in
reverse order on stack zero so that the returned word has its original
order. The output countdown belongs to the finite control.
-/

set_option autoImplicit false

namespace Holant.Oracle

structure Moore (Q : Type) where
  start : Q
  next : Q → Bool → Q
  out : Q → Word

namespace Moore

variable {Q : Type} (M : Moore Q)

def eval (w : Word) : Word := M.out (w.foldl M.next M.start)

abbrev Control := Q ⊕ Q ⊕ ((q : Q) × Fin ((M.out q).length + 1))

variable [Fintype Q]

noncomputable def numbering : Option M.Control ≃ Fin (Fintype.card M.Control + 1) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_option])

noncomputable def label (u : M.Control) := M.numbering (some u)

noncomputable def program (u : Option M.Control) :
    Instruction false (Fin (Fintype.card M.Control + 1)) (Fin 3) :=
  match u with
  | none => .halt 0
  | some (.inl q) =>
    .test 1
      (M.label (.inr (.inr ⟨q, ⟨(M.out q).length, Nat.lt_succ_self _⟩⟩)))
      (M.label (.inr (.inl (M.next q false))))
      (M.label (.inr (.inl (M.next q true))))
  | some (.inr (.inl q)) => .pop 1 (M.label (.inl q))
  | some (.inr (.inr ⟨_,⟨0,_⟩⟩)) => .halt 0
  | some (.inr (.inr ⟨q,⟨j+1,h⟩⟩)) =>
    have hj : j < (M.out q).length := Nat.lt_of_succ_lt_succ h
    .push 0 (M.out q)[j] (M.label (.inr (.inr ⟨q,⟨j,Nat.lt_succ_of_lt hj⟩⟩)))

noncomputable def compile : Machine false where
  states := Fintype.card M.Control
  extra := 0
  start := M.label (.inl M.start)
  code i := M.program (M.numbering.symm i)

theorem code_label (c : M.Control) : M.compile.code (M.label c) = M.program (some c) := by
  change M.program (M.numbering.symm (M.numbering (some c))) = _
  rw [Equiv.symm_apply_apply]

/-- The writing phase has a state for each prefix length. -/
theorem emit (q : Q) (j : ℕ) (hj : j ≤ (M.out q).length) (s : M.compile.Memory) :
    M.compile.Runs blank
      (M.label (.inr (.inr ⟨q,⟨j,Nat.lt_succ_of_le hj⟩⟩)),s)
      ((M.out q).take j ++ s 0) j := by
  induction j generalizing s with
  | zero =>
    apply Machine.Runs.halt
    simp only [Machine.step,code_label,program,List.take_zero,List.nil_append]
    rfl
  | succ j ih =>
    have hlt : j < (M.out q).length := hj
    let s' := M.compile.update s 0 ((M.out q)[j] :: s 0)
    have h := ih (Nat.le_of_succ_le hj) s'
    have he : s' 0 = (M.out q)[j] :: s 0 := by simp [s', Machine.update]
    rw [he] at h
    rw [List.take_succ_eq_append_getElem hlt, List.append_assoc]
    conv_rhs => rw [Nat.add_comm j 1]
    refine .next (c := 1) ?_ h
    simp only [Machine.step,code_label,program,s']
    rfl

/-- Scanning from an arbitrary state, with the unconsumed input on stack one. -/
theorem scan (q : Q) (x : Word) (s : M.compile.Memory) (h₀ : s 0 = []) (h₁ : s 1 = x) :
    M.compile.Runs blank (M.label (.inl q),s) (M.out (x.foldl M.next q))
      (2 * x.length + 1 + (M.out (x.foldl M.next q)).length) := by
  induction x generalizing q s with
  | nil =>
    have h := M.emit q (M.out q).length le_rfl s
    rw [h₀,List.append_nil,List.take_length] at h
    refine .next (c := 1) ?_ h
    change s (1 : Fin 3) = [] at h₁
    simp only [Machine.step,code_label,program,h₁]
  | cons b x ih =>
    let s' := M.compile.update s 1 x
    have h := ih (M.next q b) s' (by simpa [s',Machine.update] using h₀) (by simp [s',Machine.update])
    change s (1 : Fin 3) = b :: x at h₁
    have hp : M.compile.step blank (M.label (.inr (.inl (M.next q b))),s) =
        .inr (1,M.label (.inl (M.next q b)),s') := by
      simp only [Machine.step,code_label,program,h₁,List.tail_cons,s']
      rfl
    have ht : M.compile.step blank (M.label (.inl q),s) =
        .inr (1,M.label (.inr (.inl (M.next q b))),s) := by
      cases b <;> simp only [Machine.step,code_label,program,h₁]
    rw [List.length_cons,List.foldl_cons]
    have e : ∀ t : ℕ, 2 * (x.length + 1) + 1 + t = 1 + (1 + (2*x.length+1+t)) := by
      intro t
      omega
    rw [e]
    exact .next ht (.next hp h)

theorem exact_time (x : Word) :
    M.compile.Runs blank (M.compile.initial x []) (M.eval x)
      (2 * x.length + 1 + (M.eval x).length) :=
  M.scan M.start x (M.compile.initial x []).2 rfl rfl

/-- Any fixed finite state space gives a uniform bound on the final output. -/
def outputBound : ℕ := ∑ q, (M.out q).length

theorem eval_length (x : Word) : (M.eval x).length ≤ M.outputBound :=
  Finset.single_le_sum (f := fun q => (M.out q).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (x.foldl M.next M.start))

variable {X : Type}

theorem inFP (encode : X → Word) : InFP encode (fun x => M.eval (encode x)) := by
  refine ⟨M.compile,⟨M.outputBound + 2,1⟩,fun x => ⟨_,?_,M.exact_time (encode x)⟩⟩
  have h := M.eval_length (encode x)
  simp only [Bound.eval,pow_one,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem computes {encode target : X → Word} (h : ∀ x, M.eval (encode x) = target x) :
    InFP encode target := by
  have e : (fun x => M.eval (encode x)) = target := funext h
  rw [← e]
  exact M.inFP encode


end Moore
end Holant.Oracle
