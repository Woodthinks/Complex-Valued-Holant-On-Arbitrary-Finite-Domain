import Holant.ClassicalTravel
import Holant.ScalarTypedCycles

/-! An actual cycle written in local paired coordinates has the same
projective return as the corresponding chronological pure travel. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {X : Type} [Fintype X] [DecidableEq X]

private theorem travel_segment_product {n : ℕ} (p : Fin (n+1) → W.Point)
    (L : ∀ j, Matrix X (SpaceAt (p j)) ℂ)
    (R : ∀ j, Matrix (SpaceAt (p j)) X ℂ)
    (hL : ∀ j, L j * R j = 1) (hR : ∀ j, R j * L j = 1)
    (A : Fin n → Op X)
    (h : ∀ j, ∃ (c : ℂ) (T : Matrix (SpaceAt (p j.castSucc)) (SpaceAt (p j.succ)) ℂ),
      W.Leap f (p j.castSucc) (p j.succ) T ∧ A j = c • (L j.castSucc * T * R j.succ)) :
    ∃ (c : ℂ) (T : Matrix (SpaceAt (p 0)) (SpaceAt (p (Fin.last n))) ℂ),
      W.Travel f (p 0) (p (Fin.last n)) T ∧ (List.ofFn A).prod = c • (L 0 * T * R (Fin.last n)) := by
  induction n with
  | zero =>
    change ∃ (c : ℂ) (T : Op (SpaceAt (p 0))),
      W.Travel f (p 0) (p 0) T ∧ (List.ofFn A).prod = c • (L 0 * T * R 0)
    refine ⟨1,1,.refl _,?_⟩
    rw [List.ofFn_zero,List.prod_nil,one_smul,Matrix.mul_one,hL]
  | succ n ih =>
    obtain ⟨c,T,hT,hc⟩ := h 0
    obtain ⟨d,Q,hQ,hd⟩ := ih (fun j => p j.succ) (fun j => L j.succ) (fun j => R j.succ)
      (fun j => hL j.succ) (fun j => hR j.succ) (fun j => A j.succ) (fun j => h j.succ)
    refine ⟨c*d,T*Q,.cons hT hQ,?_⟩
    rw [List.ofFn_succ,List.prod_cons,hc,hd,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R (0 : Fin (n+1)).succ) (L (0 : Fin (n+1)).succ),hR,Matrix.one_mul]
    change L (0 : Fin (n+1)).castSucc * (T * (Q * R (Fin.last n).succ)) =
      L (0 : Fin (n+1)).castSucc * (T * Q) * R (Fin.last n).succ
    simp only [Matrix.mul_assoc]

private theorem conjugate_power {Y : Type} [Fintype Y] [DecidableEq Y]
    (L : Matrix X Y ℂ) (R : Matrix Y X ℂ) (hL : L * R = 1) (hR : R * L = 1)
    (T : Op Y) (e : ℕ) : (L * T * R)^e = L * T^e * R := by
  induction e with
  | zero => rw [pow_zero,pow_zero,Matrix.mul_one,hL]
  | succ e ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R L,hR,Matrix.one_mul]

theorem travel_cycle_power {n e : ℕ} (p : Fin (n+1) → W.Point)
    (L : ∀ j, Matrix X (SpaceAt (p j)) ℂ)
    (R : ∀ j, Matrix (SpaceAt (p j)) X ℂ)
    (hL : ∀ j, L j * R j = 1) (hR : ∀ j, R j * L j = 1)
    (A : Fin (n+1) → Op X)
    (h : ∀ j, ∃ (c : ℂ) (T : Matrix (SpaceAt (p j)) (SpaceAt (p (finRotate _ j))) ℂ),
      W.Leap f (p j) (p (finRotate _ j)) T ∧ A j = c • (L j * T * R (finRotate _ j)))
    (h0 : ¬ W.hit f (p 0)) (hp : W.Period f e) :
    ∃ c : ℂ, (List.ofFn A).prod ^ e = c • (1 : Op X) := by
  let wrap (j : Fin (n+2)) : Fin (n+1) := ⟨j.val % (n+1),Nat.mod_lt _ (by omega)⟩
  have hf (j : Fin (n+1)) : wrap j.castSucc = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hr (j : Fin (n+1)) : wrap j.succ = finRotate _ j := by
    by_cases hj : j.val < n
    · have ht := finRotate_of_lt hj
      rw [ht]
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hj)
    have hlast : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst j
    rw [finRotate_last]
    exact Fin.ext (Nat.mod_self _)
  have hseg (j : Fin (n+1)) :
      ∃ (c : ℂ) (T : Matrix (SpaceAt (p (wrap j.castSucc))) (SpaceAt (p (wrap j.succ))) ℂ),
        W.Leap f (p (wrap j.castSucc)) (p (wrap j.succ)) T ∧
          A j = c • (L (wrap j.castSucc) * T * R (wrap j.succ)) := by
    rw [hf,hr]
    exact h j
  obtain ⟨c,T,hT,hc⟩ := travel_segment_product (fun j => p (wrap j)) (fun j => L (wrap j))
    (fun j => R (wrap j)) (fun j => hL _) (fun j => hR _) A hseg
  have hb : wrap (Fin.last (n+1)) = 0 := Fin.ext (Nat.mod_self _)
  have ha : wrap 0 = 0 := Fin.ext (Nat.zero_mod _)
  have hex : ∃ (c : ℂ) (T : Op (SpaceAt (p 0))),
      W.Travel f (p 0) (p 0) T ∧ (List.ofFn A).prod = c • (L 0 * T * R 0) := by
    have haux : ∃ (c : ℂ) (T : Matrix (SpaceAt (p (wrap 0))) (SpaceAt (p (wrap (Fin.last (n+1))))) ℂ),
        W.Travel f (p (wrap 0)) (p (wrap (Fin.last (n+1)))) T ∧
          (List.ofFn A).prod = c • (L (wrap 0) * T * R (wrap (Fin.last (n+1)))) :=
      ⟨c,T,hT,hc⟩
    rwa [ha,hb] at haux
  obtain ⟨d,Q,hQ,hd⟩ := hex
  obtain ⟨c₀,hc₀⟩ := hp _ h0 _ hQ
  refine ⟨d^e*c₀,?_⟩
  rw [hd,smul_pow,conjugate_power (L 0) (R 0) (hL 0) (hR 0),hc₀,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hL,smul_smul]

end Holant.Pauli.Sites.Selection
