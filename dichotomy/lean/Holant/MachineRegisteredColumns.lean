import Holant.MachineRegisteredCycleFactor
import Holant.MachineTransitionPrimal

/-! The numerical primal-column certificate is a local registered cut. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.RegisteredCycle
open Matrix

variable {I J A B K : Type} [Field K] (ends : J × Bool ↪ I)
  {row : (I → A) → K} {M : Matrix A A K} {j : J} {F : Matrix (A × A) B K}

theorem pairCut_of_columns (Fcol : Columns F M) (observe : (I → A) → B)
    (spectator : ∀ x y, (∀ i, (∀ b : Bool, i ≠ ends (j,b)) → x i = y i) → observe x = observe y)
    (read : ∀ x, row x = F (x (ends (j,false)),x (ends (j,true))) (observe x)) :
    PairCut ends row M j := by
  obtain ⟨c,_,h⟩ := Fcol
  have e (x : I → A) : row x = c (observe x) * M (x (ends (j,false))) (x (ends (j,true))) :=
    (read x).trans (congrArg (fun a : Matrix A A K => a (x (ends (j,false))) (x (ends (j,true))))
      (h (observe x)))
  intro x y hs
  rw [e x,e y,spectator x y hs]
  exact mul_right_comm _ _ _

theorem pairCut_of_projective_columns {N : Matrix A A K} (Fcol : Columns F M)
    {c : K} (hN : N = c • M) (observe : (I → A) → B)
    (spectator : ∀ x y, (∀ i, (∀ b : Bool, i ≠ ends (j,b)) → x i = y i) → observe x = observe y)
    (read : ∀ x, row x = F (x (ends (j,false)),x (ends (j,true))) (observe x)) :
    PairCut ends row N j := by
  have hm := pairCut_of_columns ends Fcol observe spectator read
  intro x y hs
  have h := congrArg (c * ·) (hm x y hs)
  simpa only [hN,Matrix.smul_apply,smul_eq_mul,mul_left_comm] using h

def restrictedEnds (retain : I → Prop) (h : ∀ q, retain (ends q)) : J × Bool ↪ Subtype retain :=
  ⟨fun q => ⟨ends q,h q⟩,fun _ _ e => ends.injective (congrArg Subtype.val e)⟩

def extendRow (retain : I → Prop) [DecidablePred retain]
    (anchor : {i // ¬retain i} → A) (x : Subtype retain → A) (i : I) : A :=
  if h : retain i then x ⟨i,h⟩ else anchor ⟨i,h⟩

/-- Freezing the discarded coordinates to a live pure assignment
preserves each registered rank-one cut on the remaining row. -/
theorem pairCut_restrict (retain : I → Prop) [DecidablePred retain] (keep : ∀ q, retain (ends q))
    (anchor : {i // ¬retain i} → A) (g : (Subtype retain → A) → K)
    {c : K} (hc : c ≠ 0) (factor : ∀ x, row (extendRow retain anchor x) = c * g x)
    (cut : PairCut ends row M j) : PairCut (restrictedEnds ends retain keep) g M j := by
  intro x y hxy
  have hmore (i : I) (hn : ∀ b : Bool, i ≠ ends (j,b)) :
      extendRow retain anchor x i = extendRow retain anchor y i := by
    by_cases hi : retain i
    · have h : ∀ b : Bool, (⟨i,hi⟩ : Subtype retain) ≠ restrictedEnds ends retain keep (j,b) :=
        fun b he => hn b (congrArg Subtype.val he)
      simp only [extendRow,dite_eq_left hi,hxy ⟨i,hi⟩ h]
    · simp only [extendRow,dite_eq_right hi]
  have h := cut _ _ hmore
  have he (z : Subtype retain → A) (b : Bool) :
      extendRow retain anchor z (ends (j,b)) = z (restrictedEnds ends retain keep (j,b)) :=
    dite_eq_left (keep (j,b))
  rw [factor x,factor y,he x false,he x true,he y false,he y true,mul_assoc,mul_assoc] at h
  exact mul_left_cancel₀ hc h

theorem pairCut_reduce {R F : Type} [CommRing R] [Field F] (source : R →+* F)
    (injective : Function.Injective source) (reduce : R →+* K)
    (row : (I → A) → R) (M : Matrix A A R)
    (cut : PairCut ends (source ∘ row) (M.map source) j) :
    PairCut ends (reduce ∘ row) (M.map reduce) j := by
  intro x y h
  have he := cut x y h
  simp only [Function.comp_apply,Matrix.map_apply,← map_mul] at he
  simpa only [Function.comp_apply,Matrix.map_apply,map_mul] using congrArg reduce (injective he)

end Holant.Oracle.Transfer.RegisteredCycle
