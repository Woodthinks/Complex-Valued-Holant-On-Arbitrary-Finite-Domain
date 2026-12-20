import Holant.BinaryMarginalProduct
import Holant.BinaryPure

/-! Split each boundary bundle by factor labels. An individual factor
uses at most two positions and therefore misses an entire bundle. The
corresponding space of local assignments is a singleton. -/
set_option autoImplicit false
noncomputable section

namespace Holant.BinaryFactors
open scoped Classical

variable {A J D : Type}

private abbrev FibreWord (p : A → J) (j : J) (D : Type) :=
  {a : A // p a = j} → D

private def splitWord (p : A → J) (D : Type) : (A → D) ≃ (∀ j, FibreWord p j D) where
  toFun x _ a := x a.val
  invFun y a := y (p a) ⟨a,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext j a
    rcases a with ⟨a,h⟩
    subst j
    rfl

private def extendWord (p : A → J) (j : J) (d : D) (x : FibreWord p j D) (a : A) : D :=
  if h : p a = j then x ⟨a,h⟩ else d

private theorem extend_split (p : A → J) (j : J) (d : D) (x : A → D) (a : A)
    (h : p a = j) : x a = extendWord p j d (splitWord p D x j) a := by
  rw [extendWord,dite_eq_left h]
  rfl

private theorem occupied (p : A → J) (j : J)
    (h : ¬ Subsingleton (FibreWord p j D)) : ∃ a, p a = j := by
  by_contra he
  exact h ⟨fun _ _ => funext fun a => (he ⟨a.val,a.property⟩).elim⟩

private theorem missing {a b c : ℕ} {p : Directed.Ends a b c → J} (hp : Short p) (j : J) :
    Subsingleton (FibreWord (fun r => p (.inl r)) j D) ∨
    Subsingleton (FibreWord (fun s => p (.inr (.inl s))) j D) ∨
    Subsingleton (FibreWord (fun t => p (.inr (.inr t))) j D) := by
  by_contra h
  obtain ⟨r,hr⟩ := occupied (D := D) (fun r => p (.inl r)) j (fun hx => h (.inl hx))
  obtain ⟨s,hs⟩ := occupied (D := D) (fun s => p (.inr (.inl s))) j (fun hy => h (.inr (.inl hy)))
  obtain ⟨t,ht⟩ := occupied (D := D) (fun t => p (.inr (.inr t))) j (fun hz => h (.inr (.inr hz)))
  let pick : Fin 3 → {a // p a = j} :=
    ![⟨.inl r,hr⟩,⟨.inr (.inl s),hs⟩,⟨.inr (.inr t),ht⟩]
  have inj : Function.Injective pick := by
    intro x y he
    have eq := congrArg Subtype.val he
    fin_cases x <;> fin_cases y <;> simp [pick] at eq ⊢
  have bad := (Fintype.card_le_of_injective pick inj).trans (hp j)
  simp at bad

/-- A product of factors on disjoint sets of at most two positions
passes every three-bundle marginal test, including empty bundles. -/
theorem pass {D X Y Z : Type} [Fintype D] [Nonempty D] [Fintype X] [Fintype Y] [Fintype Z]
    {a b c : ℕ} {f : (Directed.Ends a b c → D) → ℂ} (h : Factored f)
    (u : X ≃ (Fin a → D)) (v : Y ≃ (Fin b → D)) (w : Z ≃ (Fin c → D)) :
    Marginal.Pass (fun x y z => f (Sum.elim (u x) (Sum.elim (v y) (w z)))) := by
  obtain ⟨J,finite,p,g,hp,hg,hf⟩ := h
  obtain ⟨d⟩ := (inferInstance : Nonempty D)
  let l := fun r : Fin a => p (.inl r)
  let m := fun s : Fin b => p (.inr (.inl s))
  let n := fun t : Fin c => p (.inr (.inr t))
  let T : ∀ j, Marginal.Tensor (FibreWord l j D) (FibreWord m j D) (FibreWord n j D) :=
    fun j x y z => g j (Sum.elim (extendWord l j d x)
      (Sum.elim (extendWord m j d y) (extendWord n j d z)))
  refine pass_product _ T (u.trans (splitWord l D)) (v.trans (splitWord m D))
    (w.trans (splitWord n D)) (fun j => pass_missing (T j) (missing hp j)) ?_
  intro x y z
  refine (hf _).trans (Finset.prod_congr rfl fun j _ => hg j _ _ ?_)
  intro i hi
  rcases i with r | s | t
  · exact extend_split l j d (u x) r hi
  · exact extend_split m j d (v y) s hi
  · exact extend_split n j d (w z) t hi

end Holant.BinaryFactors
