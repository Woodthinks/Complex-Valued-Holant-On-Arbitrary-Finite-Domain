import Framework.DecoderFamily
import Framework.SimulationSize

/-! On the support of the packed vertex, every internal word length is prescribed. The decoder product then becomes the zero extension of the original data tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Structure Glue

variable {D P : Type} {m : ℕ} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
variable {K : Alphabet (Word D m)} (a : 0<m) (b : P → Fin m)

theorem expand_table (h : ∀ j, Decodes K a j) (T : Diagram K P) (f : (Letters b → D) → ℂ)
    (k : T.eval=Function.extend (write b) f 0) :
    ∃ Y : Diagram K (Letters b), ∀ y,
      Y.eval y=∑ x, f x * if y=single D a ∘ x then 1 else 0 := by
  choose G t using fun i => h (b i)
  refine ⟨attach b T G,fun y => ?_⟩
  rw [attachment,k]
  symm
  apply Fintype.sum_of_injective _ (separate b)
  · intro z s
    rw [Function.extend_apply' _ _ _ s]
    exact zero_mul _
  intro x
  rw [(separate b).extend_apply,← full_test]
  apply congrArg (f x * ·)
  apply Finset.prod_congr rfl
  intro i _
  exact (t i (fun u => x ⟨i,u⟩) (fun u => y ⟨i,u⟩)).symm

theorem simulate {n : ℕ} (h : ∀ j, Decodes K a j) (T : Diagram K P)
    (u : Letters b ≃ Fin n) (f : Tensor D n)
    (k : T.eval=Function.extend (write b) (fun x => f (x ∘ u.symm)) 0) :
    ∃ Y : Diagram K (Fin n),
      Y.eval=Bond.change (r := fun _ : Unit => n) (fun _ => f) (States.inclusion (single D a)) () := by
  obtain ⟨Y,w⟩ := expand_table a b h T _ k
  refine ⟨rename Y u,Substitution.realizes K _ _ ?_ ?_⟩
  · intro x
    rw [eval_rename,w,Finset.sum_eq_single_of_mem (x ∘ u) (Finset.mem_univ _)]
    · simp [Function.comp_assoc]
    intro z _ t
    rw [ite_eq_right,mul_zero]
    exact fun e => t (funext fun j => (single D a).injective (congrFun e j).symm)
  intro y t j
  rw [eval_rename,w] at t
  obtain ⟨x,_,u'⟩ := Finset.exists_ne_zero_of_sum_ne_zero t
  have eq : y ∘ u=single D a ∘ x := by
    by_contra d
    rw [ite_eq_right d,mul_zero] at u'
    contradiction
  exact ⟨x (u.symm j),by simpa using (congrFun eq (u.symm j)).symm⟩

end Holant.Framework.Packing
