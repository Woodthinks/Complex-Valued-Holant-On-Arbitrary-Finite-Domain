import Framework.Isometry

/-! Edge insertions on the incidence model. Both slots of a loop are retained. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Bond
open Matrix
variable {E D : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
variable (f : (E × Bool → D) → ℂ)

def value (M : E → Matrix D D ℂ) :=
  ∑ w : E × Bool → D, f w * ∏ e, M e (w (e,false)) (w (e,true))

def cut (M : E → Matrix D D ℂ) (e : E) :=
  ∑ w : E × Bool → D, (f w * ∏ a ∈ Finset.univ.erase e, M a (w (a,false)) (w (a,true))) •
    Matrix.single (w (e,true)) (w (e,false)) (1 : ℂ)

theorem update (M : E → Matrix D D ℂ) (e : E) (A : Matrix D D ℂ) :
    value f (Function.update M e A) = trace (A * cut f M e) := by
  unfold value cut
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, trace_smul, trace_mul_comm, trace_single_mul, one_smul, smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e), Function.update_self, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro a ha
  rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]

theorem close (M : E → Matrix D D ℂ) (e : E) :
    value f M = trace (M e * cut f M e) := by
  simpa only [Function.update_eq_self] using update f M e (M e)

theorem identity :
    value f (fun _ => 1) = ∑ u : E → D, f (fun p => u p.1) := by
  symm
  refine Fintype.sum_of_injective (fun (u : E → D) (p : E × Bool) => u p.1)
    (fun _ _ h => funext fun e => congrFun h (e,false)) _ _ ?_ ?_
  · intro w hw
    obtain ⟨e,he⟩ : ∃ e, w (e,false) ≠ w (e,true) := by
      by_contra! hn
      apply hw
      refine ⟨fun e => w (e,false), ?_⟩
      funext ⟨e,b⟩
      cases b
      · rfl
      · exact hn e
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]), mul_zero]
  · intro u
    simp

/-- Testing a branching component with arbitrary previously inserted
elements of its space leaves the opened edge in the same space. -/
def Stable (J : Submodule ℂ (Matrix D D ℂ)) : Prop :=
  ∀ M : E → Matrix D D ℂ, (∀ e, M e = 1 ∨ M e ∈ J) → ∀ e, cut f M e ∈ J

/-- A representative may be inserted on every edge, one edge at a time. -/
theorem saturate {J : Submodule ℂ (Matrix D D ℂ)} {P : Matrix D D ℂ}
    (hp : Visible.Represents J P) (hs : Stable f J) :
    value f (fun _ => P) = value f (fun _ => 1) := by
  let M (s : Finset E) (e : E) := if e ∈ s then P else 1
  have aux (s : Finset E) : value f (M s) = value f (fun _ => 1) := by
    induction s using Finset.induction_on with
    | empty => simp [M]
    | @insert e s h ih =>
      have eq : M (insert e s) = Function.update (M s) e P := by
        funext a
        by_cases he : a = e
        · subst a; simp [M]
        · simp [M,he]
      have mem : cut f (M s) e ∈ J := hs (M s) (by
        intro i
        unfold M
        split
        · exact Or.inr hp.mem
        · exact Or.inl rfl) e
      rw [eq,update, hp.pair _ mem, ← ih, close f (M s) e,
        show M s e = 1 by simp [M,h], one_mul]
  simpa [M] using aux Finset.univ

variable {L : Type} [Fintype L]
omit [DecidableEq D] in
theorem expansion (U : D × Bool → L → ℂ) :
    value f (fun _ => Matrix.of fun i j => ∑ a, U (i,false) a * U (j,true) a) =
      ∑ y : E → L, ∑ w : E × Bool → D, f w * ∏ p, U (w p,p.2) (y p.1) := by
  unfold value
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Matrix.of_apply, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_prod_type]
  congr 1
  exact Finset.prod_congr rfl fun e _ => by rw [Fintype.prod_bool, mul_comm]

end Holant.Framework.Bond
