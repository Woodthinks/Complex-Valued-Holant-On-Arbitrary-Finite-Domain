import Holant.MachinePrepared
import Holant.ClassicalRetry

/-!
# Replacing the evolving oracle by a single current certificate

The conjunction test is reconstructed directly from the prefix of
equality gates. The last successful training and the gate ordinal
suffice to execute its pinning operation.
-/

set_option autoImplicit false
namespace Holant.Oracle.Stage
open Transitions ClassicalSum ClassicalSum.Learning
variable {ι E : Type} {D : ι → Type}

def runningTest (Q : Learning.Oracle E D) (gs : List (Gate D)) (k : ℕ) (v : Row D) :=
  Q.test v && (gs.take k).all (fun g => g.test v)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (lower : Solver) (L : Catalog D) (Q : Learning.Oracle E D) (gs : List (Gate D))

def decoded (k : ℕ) (c : Certificate D) : Learning.Oracle (Message E D) D :=
  if k = 0 then initial Q
  else accelerated L (runningTest Q gs k) (fun x => .inr (k-1,x)) (Traceback.basic c)

theorem decoded_test (k : ℕ) (c : Certificate D) :
    (decoded L Q gs k c).test = runningTest Q gs k := by
  funext v
  by_cases h : k = 0
  · subst k; simp [decoded,initial,runningTest]
  · simp [decoded,h,accelerated]

theorem next_oracle {k : ℕ} (hk : k < gs.length) (a c : Certificate D) :
    decoded L Q gs (k+1) c =
      accelerated L ((gs[k]).attach (decoded L Q gs k a)).test
        (fun x => Sum.inr (k,x)) (Traceback.basic c) := by
  have eq : runningTest Q gs (k+1) = ((gs[k]).attach (decoded L Q gs k a)).test := by
    funext v
    simp only [Gate.attach,decoded_test,runningTest,← List.take_concat_get' _ _ hk,
      List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
  simp [decoded,eq]

def advance (s : Samples D) : ℕ → Except (Message E D) (Certificate D)
  | 0 => .ok ⟨none,[]⟩
  | k+1 => (advance s k).bind fun a =>
      if hk : k < gs.length then
        Traceback.prepared lower L ((gs[k]).attach (decoded L Q gs k a)) (s k)
      else .ok a

variable (s : Samples D)
theorem advance_exact (k : ℕ) (hk : k ≤ gs.length) :
    (advance lower L Q gs s k).map (decoded L Q gs k) =
      pipeline lower L Q gs s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [advance,pipeline,← ih (Nat.le_of_succ_le hk)]
    cases advance lower L Q gs s k with
    | error _ => rfl
    | ok a =>
      have lt : k < gs.length := hk
      simp only [Except.bind,Except.map,lt,↓reduceDIte]
      rw [← Traceback.prepared_exact]
      cases Traceback.prepared lower L ((gs[k]).attach (decoded L Q gs k a)) (s k) with
      | error _ => rfl
      | ok c => exact congrArg Except.ok (next_oracle _ _ _ lt _ _)

theorem advance_size {k : ℕ} {c : Certificate D}
    (h : advance lower L Q gs s k = .ok c) : c.maps.length ≤ L.keys.length := by
  induction k generalizing c with
  | zero => cases h; exact Nat.zero_le _
  | succ k ih =>
    rw [advance] at h
    cases he : advance lower L Q gs s k with
    | error _ => simp [he,Except.bind] at h
    | ok a =>
      simp only [he,Except.bind] at h
      split at h
      · exact Traceback.prepared_length _ _ _ _ h
      · cases h; exact ih he

theorem attempt_exact (p : Pins D) :
    (advance lower L Q gs s gs.length).bind (fun a => (decoded L Q gs gs.length a).ask p) =
      attempt lower L Q gs s p := by
  unfold attempt
  rw [← advance_exact _ _ _ _ _ _ le_rfl]
  cases advance lower L Q gs s gs.length <;> rfl

def equivalent (n : ℕ) (s t : Samples D) := ∀ i < n, s i = t i

theorem attempt_congr {s t : Samples D} (h : equivalent gs.length s t) (p : Pins D) :
    attempt lower L Q gs s p = attempt lower L Q gs t p := by
  have a (k : ℕ) (hk : k ≤ gs.length) :
      pipeline lower L Q gs s k = pipeline lower L Q gs t k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pipeline,pipeline,ih (Nat.le_of_succ_le hk)]
      simp only [h k hk]
  rw [attempt,attempt,a gs.length le_rfl]

end Holant.Oracle.Stage
