import Holant.ClassicalStages
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Persistent samples and a polynomial restart bound

All equality stages share one sum of potentials. A failed test records a
row at its actual stage. This decreases exactly one summand even if later
stages triggered the test. Rebuilding the pipeline after a failure needs
no recursion on the number of equality stages.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε : Type} {D : ι → Type} {S : Set (Row D)} {m : Malcev D}
  {Q : Oracle ε D} {B : ε → Prop} {gs : List (Gate D)}
  {lower : Solver} {d k : ℕ} {X : Samples D} {x : Row D}

def update (X : Samples D) (k : ℕ) (x : Row D) : Samples D := Function.update X k (x :: X k)

theorem tracked_update (hx : Tracked S gs X) (hk : k < gs.length)
    (h : Failed (stage S gs (k+1)) (X k) x) : Tracked S gs (update X k x) := by
  intro i hi y hy
  by_cases he : i = k
  · subst i
    rw [update,Function.update_self] at hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h.1
    exact hx k hk _ hy
  rw [update,Function.update_of_ne he] at hy
  exact hx i hi y hy

variable [Fintype ι] [∀ i, Fintype (D i)]

def capacity (D : ι → Type) [∀ i, Fintype (D i)] :=
  Finset.univ.sup (fun i => Fintype.card (D i))

theorem capacity_le (D : ι → Type) [∀ i, Fintype (D i)] (i : ι) :
    Fintype.card (D i) ≤ capacity D := Finset.le_sup (f := fun i => Fintype.card (D i))
      (Finset.mem_univ i)

def allowance (D : ι → Type) [∀ i, Fintype (D i)] (n : ℕ) :=
  n * (Fintype.card (Sigma D) * (capacity D * capacity D) + 1) + 1

theorem allowance_le (hd : ∀ i, Fintype.card (D i) ≤ d) (n : ℕ) :
    allowance D n ≤ n * (Fintype.card ι * d * (d*d) + 1) + 1 := by
  have h : capacity D ≤ d := Finset.sup_le (fun i _ => hd i)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul (entry_count hd) (Nat.mul_le_mul h h)) _)) _

variable [DecidableEq ι] [∀ i, DecidableEq (D i)] (L : Catalog D)

noncomputable def charge (S : Set (Row D)) (gs : List (Gate D)) (X : Samples D)
    (i : ℕ) := potential L.entries.order (admissible {y | y ∈ X i} (stage S gs (i+1)))

noncomputable def budget (S : Set (Row D)) (gs : List (Gate D)) (X : Samples D) :=
  ∑ i ∈ Finset.range gs.length, charge L S gs X i

theorem budget_le (S : Set (Row D)) (gs : List (Gate D)) (X : Samples D) :
    budget L S gs X < allowance D gs.length := by
  have hh (i : ℕ) : charge L S gs X i ≤ Fintype.card (Sigma D) * (capacity D * capacity D) + 1 :=
    potential_bound _ _ (D := Entry D) (fun p => capacity_le D p.1)
  have he := Finset.sum_le_sum (s := Finset.range gs.length) (fun i _ => hh i)
  rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] at he
  exact Nat.lt_succ_of_le he

theorem charge_drop (hs : Stable m S) (hg : ∀ g ∈ gs, Gate.Good m g)
    (h : Failed (stage S gs (k+1)) (X k) x) :
    charge L S gs (update X k x) k < charge L S gs X k := by
  obtain ⟨_,f,hf,he⟩ := h
  have ht := stage_stable hs hg (k+1)
  unfold charge
  rw [update,Function.update_self]
  apply potential_drop _ (stable_admissible ht _) (stable_admissible ht _)
  exact refine_sample (fun _ hy => List.mem_cons_of_mem _ hy) hf List.mem_cons_self he

theorem budget_drop (hs : Stable m S) (hg : ∀ g ∈ gs, Gate.Good m g)
    (hk : k < gs.length) (h : Failed (stage S gs (k+1)) (X k) x) :
    budget L S gs (update X k x) < budget L S gs X := by
  have ht := charge_drop L hs hg h
  apply Finset.sum_lt_sum _ ⟨k,Finset.mem_range.mpr hk,ht⟩
  intro i _
  by_cases hi : i = k
  · subst i
    exact ht.le
  simp only [charge,update,Function.update_of_ne hi,le_refl]

def retry (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (gs : List (Gate D))
    (p : Pins D) : ℕ → Samples D → Except ε (Option (Row D))
  | 0, _ => .ok none
  | k+1, X =>
    match attempt lower L Q gs X p with
    | .ok y => .ok y
    | .error (.inl e) => .error e
    | .error (.inr (i,x)) => retry lower L Q gs p k (update X i x)

theorem retry_correct (hl : Solves (d+1) lower) (h : Correct B S Q) (hs : Stable m S)
    (hn : Narrow S (d+2)) (hg : ∀ g ∈ gs, Gate.Good m g) (p : Pins D)
    (hx : Tracked S gs X) (hb : budget L S gs X < k) :
    Holds B (Seed (restrictTo (joined S gs) p)) (retry lower L Q gs p k X) := by
  induction k generalizing X with
  | zero => exact False.elim (Nat.not_lt_zero _ hb)
  | succ k ih =>
    have hc := attempt_correct L hl h hs hn hg hx p
    rw [retry]
    cases he : attempt lower L Q gs X p with
    | ok y => rw [he] at hc; exact hc
    | error msg =>
      rw [he] at hc
      cases msg with
      | inl e => exact hc
      | inr z =>
        obtain ⟨i,x⟩ := z
        obtain ⟨hi,hf⟩ := hc
        exact ih (tracked_update hx hi hf)
          ((budget_drop L hs hg hi hf).trans_le (Nat.le_of_lt_succ hb))

def solveStages (lower : Solver) (L : Catalog D) (Q : Oracle ε D)
    (gs : List (Gate D)) : Oracle ε D where
  test x := Q.test x && gs.all (fun g => g.test x)
  ask p := retry lower L Q gs p (allowance D gs.length) (fun _ => [])

theorem solveStages_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (hg : ∀ g ∈ gs, Gate.Good m g) :
    Correct B (joined S gs) (solveStages lower L Q gs) := by
  constructor
  · intro x
    simp only [solveStages,Bool.and_eq_true,h.test x,List.all_eq_true,joined,Set.mem_ofPred_eq]
  · intro p
    exact retry_correct L hl h hs hn hg p (X := fun _ => []) (by simp [Tracked])
      (budget_le L S gs _)

end Learning

end Holant.ClassicalSum

