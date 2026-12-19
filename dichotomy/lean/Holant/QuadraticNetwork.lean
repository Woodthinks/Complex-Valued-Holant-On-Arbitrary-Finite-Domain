import Holant.QuadraticCosts
import Holant.Network

/-!
# Quadratic evaluation for Holant diagrams

Each vertex weight is pulled back by its ordered incidence map. A loop selects
the same coordinate twice. The generic evaluator therefore computes exactly
the original wiring sum, including empty diagrams and equality labels.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {D K I : Type} [AddCommGroup D] [Field K] {b : ℕ}

namespace Network

variable {r : I → ℕ} {v n : ℕ} (G : Wiring r (Fin v) (Fin n) Empty)

def read (a : Fin v) : (Fin n → D) →+ (Fin (r (G.label a)) → D) :=
  AddMonoidHom.mk' (fun u => G.port u Empty.elim a) (by
    intro u w
    funext j
    simp only [Wiring.port,Pi.add_apply]
    cases G.pin ⟨a,j⟩ with
    | inl p => rfl
    | inr t => exact t.elim)

variable (W : ∀ i, Weight (Fin (r i) → D) K b)

def factors : List (Weight (Fin n → D) K b) :=
  (List.finRange v).map fun a => (W (G.label a)).pull (read G a)

theorem factors_length : (factors G W).length = v := by
  rw [factors,List.length_map,List.length_finRange]

variable [Fintype D] [DecidableEq K] (letters : List D) (full : ∀ d, d ∈ letters)

def evaluate : K :=
  Product.evaluate (D := fun _ : Fin n => D) (fun _ => letters) (fun _ => full)
    (fun _ => le_refl (Fintype.card D)) (factors G W)

theorem evaluate_correct (f : ∀ i, (Fin (r i) → D) → K)
    (h : ∀ i x, (W i).val x = f i x) :
    evaluate G W letters full = G.eval f Empty.elim := by
  rw [evaluate,Product.evaluate_correct,Wiring.eval]
  apply Finset.sum_congr rfl
  intro u _
  rw [Weight.product,factors,List.map_map,← List.prod_toFinset _ (List.nodup_finRange v),
    List.toFinset_finRange,Wiring.term]
  exact Finset.prod_congr rfl (fun a _ => h _ _)

end Network

namespace Weight

variable [Fintype D] [DecidableEq D] (hb : Fintype.card D ≤ b)

def difference : (Fin 2 → D) →+ D :=
  Pi.evalAddMonoidHom (fun _ : Fin 2 => D) 0 - Pi.evalAddMonoidHom (fun _ : Fin 2 => D) 1

local instance bottom : DecidablePred (fun z : D => z ∈ (⊥ : AddSubgroup D)) :=
  fun z => decidable_of_iff (z = 0) AddSubgroup.mem_bot.symm

def equality : Weight (Fin 2 → D) K b :=
  (coset (⊥ : AddSubgroup D) 0 (1:K) Phase.one hb one_ne_zero).pull difference

theorem equality_val (x : Fin 2 → D) :
    (equality hb).val x = if x 0 = x 1 then (1:K) else 0 := by
  change table (⊥ : AddSubgroup D) 0 (1:K) Phase.one (x 0 - x 1) = _
  by_cases h : x 0 = x 1
  · simp [table,h,Phase.one]
  · simp [table,h,sub_eq_zero]

end Weight

namespace Fixed

variable [Fintype D] [DecidableEq D] {F : Alphabet D} (hb : Fintype.card D ≤ b)
  (W : ∀ i, Weight (Fin (F.arity i) → D) ℂ b)

noncomputable def alphabet : ∀ i, Weight (Fin (F.degree i) → D) ℂ b
  | none => Weight.equality hb
  | some i => W i

variable (letters : List D) (full : ∀ d, d ∈ letters)

noncomputable def evaluate (G : Instance F) :=
  Network.evaluate G.graph (alphabet hb W) letters full

theorem evaluate_correct (h : ∀ i x, (W i).val x = F.entry i x) (G : Instance F) :
    evaluate hb W letters full G = partition G := by
  apply Network.evaluate_correct G.graph (alphabet hb W) letters full F.table
  intro i x
  cases i with
  | none => exact Weight.equality_val hb x
  | some i => exact h i x

end Fixed

end Holant.Quadratic

