import Framework.Glue
import Framework.Marginal

/-! A diagram realizing the active entries of a marginal. Every summed
edge has exactly two pins. The remaining scalar counts dummy assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Ports
open Glue
variable {A D : Type} [DecidableEq A] {F : Alphabet D} {s t : Finset A}

def separate (le : t ⊆ s) : s ≃ (↥(s \ t) ⊕ ↥t) where
  toFun i := if h : i.val ∈ t then .inr ⟨_,h⟩ else .inl ⟨_,Finset.mem_sdiff.mpr ⟨i.property,h⟩⟩
  invFun
    | .inl i => ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
    | .inr i => ⟨i.val,le i.property⟩
  left_inv i := by by_cases h : i.val ∈ t <;> simp [h]
  right_inv := by
    rintro (⟨i,h⟩|⟨i,h⟩)
    · simp [(Finset.mem_sdiff.mp h).2]
    · simp [h]

def ends (t : Finset A) : (↥t ⊕ ↥t) ≃ ↥(both t) where
  toFun
    | .inl i => ⟨(i.val,false),mem_both.mpr i.property⟩
    | .inr i => ⟨(i.val,true),mem_both.mpr i.property⟩
  invFun i := if i.val.2 then .inr ⟨i.val.1,mem_both.mp i.property⟩
    else .inl ⟨i.val.1,mem_both.mp i.property⟩
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨⟨i,_|_⟩,h⟩ <;> rfl

def contract (le : t ⊆ s) (G H : Diagram F s) : Diagram F (both t) :=
  rename (join (rename G (separate le)) (rename H (separate le))) (ends t)

theorem contract_size (le : t ⊆ s) (G H : Diagram F s) :
    (contract le G H).vertices = G.vertices + H.vertices := by
  exact vertices (rename G (separate le)) (rename H (separate le))

variable [Fintype D] [DecidableEq D]

def val (G : Diagram F s) (x : A → D) := G.eval (fun i => x i.val)

omit [DecidableEq D] [Fintype D] in
theorem read_side (le : t ⊆ s) (x y : A → D) :
    Sum.elim (fun i : ↥(s \ t) => y i.val) (fun i : t => x i.val) ∘ separate le =
    fun i : s => paste t x y i.val := by
  funext i
  by_cases h : i.val ∈ t <;> simp [separate,h,paste]

variable [Fintype A]

def copies (s : Finset A) (D : Type) [Fintype D] : ℂ :=
  Fintype.card ({i // i ∉ s} → D)

omit [DecidableEq D] in
theorem restrict_sum (s : Finset A) (f : (↥s → D) → ℂ) :
    ∑ x : A → D, f (fun i => x i.val) = copies s D * ∑ u, f u := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => D)
  have h := e.sum_comp (fun p => f p.1)
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  exact h

theorem contract_eval (le : t ⊆ s) (G H : Diagram F s) (x : A × Bool → D) :
    copies (s \ t) D * val (contract le G H) x =
      ∑ z : A → D, val G (paste t (side x false) z) * val H (paste t (side x true) z) := by
  unfold val contract
  rw [eval_rename,eval_join,← restrict_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [eval_rename,eval_rename]
  exact congrArg₂ (· * ·) (congrArg G.eval (read_side le (side x false) z))
    (congrArg H.eval (read_side le (side x true) z))

end Holant.Framework.Ports
