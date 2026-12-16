import Holant.Automaton
import Holant.Criterion
import Holant.Encoding
import Mathlib.Tactic.DeriveFintype

/-! One-state evaluation for zero and phase weights. On one state the
marginal test is automatic at every boundary. When the local weights belong
to a finite multiplicative monoid, only a finite running product is needed. -/

set_option autoImplicit false
namespace Holant.FiniteProduct
open Holant.Directed Oracle Encoding

theorem pass_subsingleton {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Subsingleton Y] [Subsingleton Z] (t : Marginal.Tensor X Y Z) :
    Marginal.Pass t := by
  apply Marginal.pass_of_diagonal
  intro y z v w h
  exact (h.elim (fun e => e (Subsingleton.elim _ _))
    (fun e => e (Subsingleton.elim _ _))).elim

theorem passes {D : Type} [Fintype D] [DecidableEq D] [Subsingleton D]
    (F : Alphabet D) : Passes F := by
  intro G T _ _ _ a b c g X Y Z _ _ _ u v w
  have : Subsingleton Y := ⟨fun y z => v.injective (Subsingleton.elim _ _)⟩
  have : Subsingleton Z := ⟨fun y z => w.injective (Subsingleton.elim _ _)⟩
  exact pass_subsingleton _

variable {M : Type} {n : ℕ}

inductive State (M : Type) (n : ℕ) where
  | ready (z : M)
  | marker (z : M) (i : Fin (n+1))
  | payload (z : M) (i : Fin (n+1))
  | done (z : M)
deriving Fintype

def incr (i : Fin (n+1)) : Fin (n+1) := ⟨min (i.val+1) n, by omega⟩

def unpack : Fin (n+1) → Option (Fin n)
  | ⟨0,_⟩ => none
  | ⟨i+1,h⟩ => some ⟨i, Nat.lt_of_succ_lt_succ h⟩

variable [CommMonoid M] (f : Option (Fin n) → M)

def transition : State M n → Bool → State M n
  | .ready z, true => .marker z 0
  | .ready z, false => .done z
  | .marker z i, true => .payload z i
  | .marker z i, false => .ready (z * f (unpack i))
  | .payload z i, _ => .marker z (incr i)
  | .done z, _ => .done z

theorem read_number (w : Word) (z : M) (k : ℕ) (i : Fin (n+1)) (h : i.val + k ≤ n) :
    (push (unary k) w).foldl (transition f) (.marker z i) =
    w.foldl (transition f) (.ready (z * f (unpack ⟨i.val+k,by omega⟩))) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hi : (incr i).val = i.val + 1 := Nat.min_eq_left (by omega)
    have hb : (incr i).val + k ≤ n := by omega
    have he : (⟨i.val+(k+1),by omega⟩ : Fin (n+1)) = ⟨(incr i).val+k,by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [he]
    simpa only [unary, List.replicate_succ, push, List.foldl_cons, transition]
      using ih (incr i) hb

theorem read_label (w : Word) (z : M) (l : Option (Fin n)) :
    (push (label l) w).foldl (transition f) (.marker z 0) =
    w.foldl (transition f) (.ready (z * f l)) := by
  cases l with
  | none => rfl
  | some i =>
    have h := read_number f w z (i.val+1) 0 (by simp)
    rw [show label (some i) = unary (i.val+1) from
      (by simp [label,unary,List.replicate_succ]), h]
    simp [unpack]

theorem finish (w : Word) (z : M) :
    w.foldl (transition f) (.done z) = .done z := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem read_header (w : Word) (z : M) (ls : List (Option (Fin n))) :
    (header ls w).foldl (transition f) (.ready z) = .done (z * (ls.map f).prod) := by
  induction ls generalizing z with
  | nil => simpa [header, transition] using finish f w z
  | cons l ls ih =>
    simp only [header, List.foldl_cons, transition, read_label, ih, List.map_cons,
      List.prod_cons, mul_assoc]

section
variable {D : Type} [Fintype D] [DecidableEq D] [Unique D] {F : Alphabet D}

theorem partition_product (G : Instance F) :
    partition G = ∏ v, F.table (G.graph.label v) (fun _ => default) := by
  unfold partition Diagram.eval Wiring.eval
  rw [Fintype.sum_unique]
  unfold Wiring.term
  exact Finset.prod_congr rfl fun v _ => congrArg _ (Subsingleton.elim _ _)

end

def phases (k : ℕ) : Submonoid ℂ where
  carrier := {z | z = 0 ∨ z^k = 1}
  one_mem' := .inr (one_pow _)
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha|ha
    · exact .inl (by rw [ha,zero_mul])
    rcases hb with hb|hb
    · exact .inl (by rw [hb,mul_zero])
    exact .inr (by rw [mul_pow,ha,hb,one_mul])

theorem phases_finite {k : ℕ} (hk : 0 < k) : Finite (phases k) := by
  classical
  let s := (Polynomial.X ^ k - Polynomial.C (1 : ℂ)).roots.toFinset
  have h (z : phases k) : z.val ∈ insert (0 : ℂ) s := by
    rcases z.property with h|h
    · exact Finset.mem_insert.mpr (.inl h)
    apply Finset.mem_insert.mpr
    right
    rw [show s = _ from rfl, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hk (1 : ℂ))]
    simp [Polynomial.IsRoot, h]
  exact Finite.of_injective (fun z : phases k => (⟨z.val,h z⟩ : ↥(insert (0 : ℂ) s)))
    (fun _ _ e => Subtype.ext (congrArg (fun t : ↥(insert (0 : ℂ) s) => t.val) e))

section
variable {D : Type} [Fintype D] [DecidableEq D] [Unique D] (F : Alphabet D)

/-- The output table has finitely many addresses. Unreachable addresses
can be filled arbitrarily. Its contents are constants of the fixed language. -/
noncomputable def answerAt (z : ℂ) : Word := by
  classical
  exact if h : ∃ G : Instance F, partition G = z then target (Classical.choose h) else []

omit [Unique D] in
theorem answerAt_correct (G : Instance F) : answerAt F (partition G) = target G := by
  have h : ∃ H : Instance F, partition H = partition G := ⟨G,rfl⟩
  unfold answerAt
  rw [dite_eq_left h, target_eq_iff]
  exact Classical.choose_spec h

variable (W : Submonoid ℂ)
variable (hw : ∀ l, F.table l (fun _ => default) ∈ W)

include hw in
noncomputable def entry (l : F.Label) : W := ⟨F.table l (fun _ => default), hw l⟩

include hw in
noncomputable def machine : Moore (State W F.count) where
  start := .ready 1
  next := transition (entry F W hw)
  out
    | .done z => answerAt F z.val
    | _ => []

theorem evaluates (G : Instance F) :
    (machine F W hw).eval (input G) = target G := by
  unfold Moore.eval input machine
  simp only [read_header, one_mul, List.map_ofFn, List.prod_ofFn]
  apply Eq.trans _ (answerAt_correct F G)
  congr 1
  rw [partition_product]
  exact map_prod W.subtype _ _

include hw in
theorem inFP [Finite W] : InFP input (target (F := F)) := by
  let _ := Fintype.ofFinite W
  exact (machine F W hw).computes (evaluates F W hw)

theorem phase_inFP {k : ℕ} (hk : 0 < k)
    (h : ∀ (i : Fin F.count) (x : Fin (F.arity i) → D),
        F.entry i x = 0 ∨ F.entry i x ^ k = 1) :
    InFP input (target (F := F)) := by
  have : Finite (phases k) := phases_finite hk
  apply inFP F (phases k)
  rintro (_ | i)
  · change (if (default : D) = default then (1 : ℂ) else 0) ∈ phases k
    simp
  · exact h i _

end

end Holant.FiniteProduct
