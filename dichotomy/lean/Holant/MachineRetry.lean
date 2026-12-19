import Holant.MachineLoop
import Holant.MachineStage

/-!
# Logged retries

A counterexample adds one stage-indexed record. Stage numbers outside
the pipeline are dropped. They can never affect a future call, even for
a lower procedure returning arbitrary messages.
-/

set_option autoImplicit false
namespace Holant.Oracle.Stage
open Transitions ClassicalSum ClassicalSum.Learning
variable {ι E : Type} {D : ι → Type}

abbrev Log (D : ι → Type) := List (ℕ × Row D)

def saved (a : Log D) : Samples D :=
  fun i => a.filterMap (fun z => if z.1 = i then some z.2 else none)

def record (n : ℕ) (a : Log D) (i : ℕ) (v : Row D) : Log D :=
  if i < n then (i,v)::a else a

theorem saved_record {n : ℕ} {a : Log D} {s : Samples D} (h : equivalent n (saved a) s)
    (i : ℕ) (v : Row D) : equivalent n (saved (record n a i v)) (update s i v) := by
  intro j hj
  have e := h j hj
  unfold saved at e ⊢
  by_cases ht : i = j
  · subst i
    simp [record,hj,update,e]
  · have neq := Ne.symm ht
    unfold record
    split <;> simp [ht,update,neq,e]

def receive (n : ℕ) (a : Log D) :
    Except (Message E D) (Option (Row D)) → Except (Except E (Option (Row D))) (Log D)
  | .ok v => .error (.ok v)
  | .error (.inl e) => .error (.error e)
  | .error (.inr z) => .ok (record n a z.1 z.2)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (lower : Solver) (L : Catalog D) (Q : Learning.Oracle E D) (gs : List (Gate D)) (p : Pins D)

def turn (a : Log D) := receive gs.length a (attempt lower L Q gs (saved a) p)

theorem retry_exact_aux (k : ℕ) {a : Log D} {s : Samples D}
    (h : equivalent gs.length (saved a) s) :
    Iter.result (.ok none) (Iter.run (turn lower L Q gs p) a k) =
      retry lower L Q gs p k s := by
  induction k generalizing a s with
  | zero => rfl
  | succ k ih =>
    rw [Iter.succ,retry,show turn lower L Q gs p a =
      receive gs.length a (attempt lower L Q gs s p) by
        unfold turn; rw [attempt_congr _ _ _ _ h]]
    cases attempt lower L Q gs s p with
    | ok _ => rfl
    | error u =>
      cases u with
      | inl _ => rfl
      | inr z => exact ih (saved_record h z.1 z.2)

theorem retry_exact (k : ℕ) :
    Iter.result (.ok none) (Iter.run (turn lower L Q gs p) [] k) =
      retry lower L Q gs p k (fun _ => []) :=
  retry_exact_aux _ _ _ _ _ _ (fun _ _ => rfl)

theorem run_size {k : ℕ} {w : Log D} (hw : Iter.run (turn lower L Q gs p) [] k = .ok w) :
    w.length ≤ k ∧ ∀ z ∈ w, z.1 < gs.length := by
  refine Iter.invariant (fun m v => v.length ≤ m ∧ ∀ z ∈ v, z.1 < gs.length)
    ⟨le_rfl,by simp⟩ ?_ hw
  intro n a b ha hb
  unfold turn at hb
  cases he : attempt lower L Q gs (saved a) p with
  | ok _ => simp [he,receive] at hb
  | error u =>
    cases u with
    | inl _ => simp [he,receive] at hb
    | inr z =>
      simp only [he,receive,Except.ok.injEq] at hb
      subst b
      unfold record
      split
      · next hz =>
        exact ⟨Nat.succ_le_succ ha.1,fun z' hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hz
          · exact ha.2 _ hm⟩
      · exact ⟨ha.1.trans (Nat.le_succ _),ha.2⟩

end Holant.Oracle.Stage
