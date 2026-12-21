import Framework.Transfer
import Mathlib.FieldTheory.Finite.Trace

/-! Names of states, maps with equally sized fibres, and zero extension. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.States
variable {D L V E I B : Type} {r : I → ℕ}

def pull (p : L → D) (f : (i : I) → (Fin (r i) → D) → ℂ)
    (i : I) (w : Fin (r i) → L) := f i (p ∘ w)

variable (G : Wiring r V E B) (f : (i : I) → (Fin (r i) → D) → ℂ)
  [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]

omit [Fintype D] [Fintype E] [DecidableEq E] [Fintype L] in
theorem term (p : L → D) (u : E → L) (x : B → L) :
    G.term (pull p f) u x = G.term f (p ∘ u) (p ∘ x) := by
  unfold Wiring.term pull
  refine Finset.prod_congr rfl fun i _ => ?_
  apply congrArg
  funext j
  unfold Wiring.port
  rw [Function.comp_apply]
  cases G.pin ⟨i,j⟩ <;> rfl

/-- This includes isomorphisms between two presentations of a finite
field. It preserves every open diagram with its ordered boundary. -/
theorem relabel (e : L ≃ D) (x : B → L) :
    G.eval (pull e f) x = G.eval f (e ∘ x) := by
  apply Fintype.sum_equiv ((Equiv.refl E).arrowCongr e)
  exact fun u => term G f e u x

theorem equal_fibres {p : L → D} (x : B → L) {S : Type} [Fintype S]
    (a : L ≃ D × S) (h : ∀ i, (a i).1 = p i) :
    G.eval (pull p f) x = (Fintype.card S : ℂ)^Fintype.card E * G.eval f (p ∘ x) := by
  let e : (E → L) ≃ (E → D) × (E → S) :=
    ((Equiv.refl E).arrowCongr a).trans
      (Equiv.arrowProdEquivProdArrow E (fun _ => D) (fun _ => S))
  have ht (u : E → L) : (e u).1 = p ∘ u := funext fun i => h (u i)
  calc
    _ = ∑ y : (E → D) × (E → S), G.term f y.1 (p ∘ x) :=
      Fintype.sum_equiv e _ _ (fun u => by rw [ht,term])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fun,nsmul_eq_mul,
        Nat.cast_pow, ← Finset.mul_sum]
      rfl

theorem quotient [DecidableEq D] (p : L → D) (x : B → L) (q : ℕ)
    (h : ∀ i, Fintype.card {u : L // p u = i} = q) :
    G.eval (pull p f) x = (q : ℂ)^Fintype.card E * G.eval f (p ∘ x) := by
  let a : (i : D) → {u : L // p u = i} ≃ Fin q :=
    fun i => Fintype.equivOfCardEq ((h i).trans (Fintype.card_fin q).symm)
  let e := (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaEquivProdOfEquiv a)
  have eq : ∀ i, (e i).1 = p i := fun _ => rfl
  simpa using equal_fibres G f x e eq

open Matrix
variable [DecidableEq L]

def inclusion (e : D ↪ L) : Matrix D L ℂ :=
  Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype D] in
theorem inclusion_pair [DecidableEq D] (e : D ↪ L) :
    inclusion e * (inclusion e)ᵀ = 1 := by
  ext i j
  simp [Matrix.mul_apply,inclusion, Matrix.one_apply,e.injective.eq_iff,eq_comm]

omit [Fintype L] in
theorem on_image (e : D ↪ L) (i : I) (x : Fin (r i) → D) :
    Bond.change f (inclusion e) i (e ∘ x) = f i x := by
  classical
  simp only [Bond.change,inclusion,of_apply,Function.comp_apply,e.injective.eq_iff,
    Fintype.prod_boole,← funext_iff]
  simp

omit [Fintype L] in
theorem off_image (e : D ↪ L) (i : I) (x : Fin (r i) → L)
    (h : ∃ j, x j ∉ Set.range e) : Bond.change f (inclusion e) i x = 0 := by
  obtain ⟨j,hj⟩ := h
  refine Finset.sum_eq_zero fun w _ => ?_
  have he : e (w j) ≠ x j := fun he => hj ⟨_,he⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclusion,he]),mul_zero]

theorem zero_extension [DecidableEq D] (H : Wiring r V E Empty) (e : D ↪ L) :
    H.eval (Bond.change f (inclusion e)) Empty.elim = H.eval f Empty.elim :=
  Bond.holographic H f _ (inclusion_pair e)

end Holant.Framework.States
