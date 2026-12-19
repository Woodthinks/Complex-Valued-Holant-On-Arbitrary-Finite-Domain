import Holant.ChannelFlagTest

/-!
# Local mass and moment equations

A sign bit encodes the two inequalities of each equality. Restricting
the admitted charts requires no change in the incidence types.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

variable [∀ e, Finite (V e)]

namespace Patch


open Poly

abbrev Constraint (P : Patch K V) :=
  Bool ⊕ (Σ j : P.Occ, Testers K (V (P.edge j)) × Bool) ⊕ P.Chart × (Unit ⊕ P.Check)

variable {I : Type} (P : Patch K V) (A : P.Chart → Prop) (u : Row I)
  (M : ∀ e, Testers K (V e) → Row I) (p : P.Chart → Row I) (w : P.Chart → P.Weight I)

def rows : P.Constraint → Row I :=
  Sum.elim (fun a => polar a ((∑ b, p b) - u)) <| Sum.elim
    (fun r => polar r.2.2 ((∑ b, ∑ i ∈ pivotsOf (b r.1) (test K r.2.1), w b r.1 i) -
      M (P.edge r.1) r.2.1))
    (fun c => Sum.elim (fun _ => if A c.1 then 0 else -p c.1)
      (P.check c.1 (p c.1) (w c.1)) c.2)

def marked (b : P.Chart) (j : P.Occ) (i k : P.Idx j) : P.Constraint :=
  .inr (.inr (b,.inr (P.order j i k)))

variable [Fintype I] (x : I → ℝ)

theorem rows_strict (b : P.Chart) (j : P.Occ) {i k : P.Idx j} (hik : i ≤ k) :
    0 < eval (P.rows A u M p w (P.marked b j i k)) x ↔
      eval (w b j i) x < eval (w b j k) x := by
  simp only [marked,rows,Sum.elim_inr,P.check_order b _ _ x j hik,sub_pos]

theorem rows_iff : Feasible (P.rows A u M p w) x ↔
    P.Distribution (eval u x) (fun e r => eval (M e r) x)
      (fun b => eval (p b) x) (fun b j i => eval (w b j i) x) ∧
      ∀ b, 0 < eval (p b) x → A b := by
  constructor
  · intro h
    have d (b : P.Chart) : P.Sample b (eval (p b) x) (fun j i => eval (w b j i) x) :=
      (P.check_iff b _ (w b) x).mp fun i => h (.inr (.inr (b,.inr i)))
    refine ⟨⟨?_,d,?_⟩,?_⟩
    · have t : ∀ a, 0 ≤ eval (polar a ((∑ b, p b) - u)) x := fun a => h (.inl a)
      simpa only [eval_sub,eval_sum,sub_eq_zero] using (polar_nonneg x _).mp t
    · intro j r
      have t : ∀ a, 0 ≤ eval (polar a ((∑ b, ∑ i ∈ pivotsOf (b j) (test K r), w b j i) -
          M (P.edge j) r)) x := fun a => h (.inr (.inl ⟨j,r,a⟩))
      simpa only [eval_sub,eval_sum,sub_eq_zero] using (polar_nonneg x _).mp t
    · intro b hb
      by_contra he
      have e := h (.inr (.inr (b,.inl ())))
      simp [rows,he] at e
      exact hb.not_ge e
  · rintro ⟨d,g⟩ (a|⟨j,r,a⟩|⟨b,_|i⟩)
    · exact (polar_nonneg x ((∑ b, p b) - u)).mpr (by rw [eval_sub,eval_sum,d.total,sub_self]) a
    · exact (polar_nonneg x ((∑ b, ∑ i ∈ pivotsOf (b j) (test K r), w b j i) -
        M (P.edge j) r)).mpr (by simp only [eval_sub,eval_sum,d.entries,sub_self]) a
    · by_cases he : A b
      · simp [rows,he]
      · simpa [rows,he] using le_of_not_gt (mt (g b) he)
    · exact (P.check_iff b _ (w b) x).mpr (d.localTest b) i


end Patch

end Holant.Channel.Filtration