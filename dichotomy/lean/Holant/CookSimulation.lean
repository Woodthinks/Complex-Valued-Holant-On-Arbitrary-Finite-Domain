import Holant.CookStep

/-!
# Parsimonious simulation of the verifier

There is one circuit variable per certificate bit. No auxiliary wires
are counted. The number of layers is the verifier's time bound. Capacity
is initially the sum of the two input lengths plus this bound, leaving
room even if every step pushes to the same stack.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Cook
open Oracle

variable (M : Machine false)

theorem run_layers (k n : ℕ) (s : M.State) (b : Bool)
    (run : ∃ t ≤ n, M.Runs blank s [b] t)
    (cap : ∀ i, (s.2 i).length + n ≤ k) :
    evaluate (table (answer M))
      (view ((List.replicate n (layer M k)).foldl advance (embed M s)) 0) = b := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t,ht,r⟩ := run
    rw [List.replicate_zero,List.foldl_nil,evaluate_table]
    cases r with
    | halt h => exact (tick_halt M h).2
    | next he _ =>
      have := (tick_step M he).1
      omega
  | succ n ih =>
    have step : (∃ t ≤ n, M.Runs blank (tick M s) [b] t) ∧
        ∀ i, ((tick M s).2 i).length + n ≤ k := by
      obtain ⟨t,ht,r⟩ := run
      cases r with
      | halt h =>
        rw [(tick_halt M h).1]
        exact ⟨⟨0,Nat.zero_le _,.halt h⟩,fun i => (Nat.le_succ _).trans (cap i)⟩
      | @next _ u _ c t he hr =>
        obtain ⟨hc,hu⟩ := tick_step M he
        rw [hu]
        refine ⟨⟨t,by omega,hr⟩,?_⟩
        have hs : ∀ i, (s.2 i).length ≤ k-(n+1) := fun i => by have := cap i; omega
        intro i
        have h := Machine.step_size he hs i
        have := cap i
        omega
    rw [List.replicate_succ,List.foldl_cons,layer_correct M s
      (k := k) (fun i => (Nat.le_add_right _ _).trans (step.2 i))]
    exact ih _ step.1 step.2

theorem load_const (x w : Word) (p : ℕ) : load w (x.map some) p = cell x[p]? := by
  unfold load
  rw [List.getElem?_map]
  cases x[p]? <;> rfl

theorem load_witness (w : Word) (p : ℕ) :
    load w (List.replicate w.length none) p = cell w[p]? := by
  unfold load
  rw [List.getElem?_replicate]
  by_cases h : p < w.length
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,List.getElem?_eq_none (Nat.le_of_not_gt h)]

def bankInputs (x : Word) (len : ℕ) (i : M.Index) : List (Option Bool) :=
  if i.val = 1 then x.map some else if i.val = 2 then List.replicate len none else []

def unroll (x : Word) (len depth width : ℕ) : Net (M.states+1) (M.extra+3) width where
  shared := oneHot M.start
  inputs := bankInputs M x len
  layers := List.replicate depth (layer M width)
  output := table (answer M)

theorem init_correct (x w : Word) (depth width : ℕ) :
    (unroll M x w.length depth width).initial w = embed M (M.initial x w) := by
  simp only [Net.initial,unroll,embed,Machine.initial]
  congr 1
  funext i p
  unfold bankInputs
  split
  · exact load_const x w p
  split
  · exact load_witness w p
  · simp [load]

theorem unroll_correct (x w : Word) (depth width : ℕ) (b : Bool)
    (run : M.Within blank x w [b] depth) (cap : x.length + w.length + depth ≤ width) :
    (unroll M x w.length depth width).eval w = b := by
  unfold Net.eval
  rw [init_correct]
  refine run_layers M width depth _ b run ?_
  intro i
  simp only [Machine.initial]
  split
  · omega
  split
  · omega
  · rw [List.length_nil]
    omega

variable (v : Verifier)

def capacity (x : Word) : ℕ := x.length + v.length.eval x.length + v.time.eval x.length

def compile (x : Word) : Circuit :=
  ⟨v.machine.states+1,v.machine.extra+3,capacity v x,v.length.eval x.length,
    unroll v.machine x (v.length.eval x.length) (v.time.eval x.length) (capacity v x)⟩

theorem holds_iff (x : Word) (w : Witness v x) :
    holds (compile v x) w = true ↔ Accept v x w := by
  have hw : (List.ofFn w).length = v.length.eval x.length := by simp
  obtain ⟨b,hb⟩ := v.total x (List.ofFn w) hw
  have r : holds (compile v x) w = b := by
    have e := unroll_correct v.machine x (List.ofFn w) (v.time.eval x.length)
      (capacity v x) b hb (by unfold capacity; rw [hw])
    rw [hw] at e
    exact e
  rw [r]
  constructor
  · intro h
    rw [h] at hb
    exact hb
  · intro h
    exact (List.cons.inj (hb.unique h)).1

theorem parsimonious (x : Word) : satisfying (compile v x) = count v x := by
  have h := @Finset.filter_congr (Witness v x) (fun w => holds (compile v x) w = true)
    (Accept v x) (fun _ => inferInstance) (fun _ => Classical.propDecidable _)
    Finset.univ (fun w _ => holds_iff v x w)
  exact congrArg Finset.card h

theorem target_compile (x : Word) : target (compile v x) = (count v x).bits :=
  congrArg Nat.bits (parsimonious v x)

end Holant.Cook

