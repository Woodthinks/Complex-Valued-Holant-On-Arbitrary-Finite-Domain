import Framework.WordCone

/-! Combining the homogeneous interpolations one color at a time yields a Cartesian product of word lists. Its exponent is the number of fixed transfer types, independent of input size. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Query
open Matrix Interpolation

variable {A D E T : Type} [Fintype D] [DecidableEq D]
variable [Fintype T] [DecidableEq T] [Fintype E]
variable (f : A → Mat D) {M : Mat D}

theorem combine {S : T → Type} [∀ t, Fintype (S t)]
    (u : E → T) (x : E → ℂ) (c : (t : T) → S t → ℂ)
    (w : (t : T) → S t → E → ℂ)
    (h : ∀ t, (∏ e : {e // u e=t}, x e.val)=
      ∑ i, c t i * ∏ e : {e // u e=t}, w t i e.val) :
    (∏ e, x e)=∑ i : ∀ t, S t, (∏ t, c t (i t)) * ∏ e, w (u e) (i (u e)) e := by
  rw [← Fintype.prod_fiberwise u x]
  simp only [h,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib,← Fintype.prod_fiberwise u (fun e => w (u e) (i (u e)) e)]
  apply congrArg ((∏ t, c t (i t)) * ·)
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun e _ => ?_
  exact congrArg (fun j => w j (i j) e.val) e.property.symm

theorem joint (Z : T → Mat D) (p : ∀ t, Z t ∈ generated f) (u : E → T) :
    ∃ (S : Type) (_ : Fintype S) (c : S → ℂ) (w : S → T → List A),
      Fintype.card S ≤ allowance D (Fintype.card E)^Fintype.card T ∧
      (∀ i t, (w i t).length ≤ allowance D (Fintype.card E)) ∧
      ∀ x : E → D × D, (∏ e, tab (Z (u e)) (x e))=
        ∑ i, c i * ∏ e, tab (word f (w i (u e))) (x e) := by
  choose s c k l b using fun t => batch f (p t) {e // u e=t}
  have t (j : T) : bound D (Fintype.card {e // u e=j}) ≤ allowance D (Fintype.card E) :=
    cap (Fintype.card_subtype_le _)
  refine ⟨(∀ j, s j),inferInstance,(fun i => ∏ j, c j (i j)),fun i j => (i j).val,?_,
    fun i j => (l j _).trans (t j),fun x => ?_⟩
  · rw [Fintype.card_pi]
    have a := Finset.prod_le_prod (s := Finset.univ)
      (f := fun j => Fintype.card (s j)) (g := fun _ => allowance D (Fintype.card E))
      (fun j _ => by simpa using (k j).trans (t j))
    simpa only [Finset.prod_const,Finset.card_univ] using a
  refine combine u _ c (fun j i e => tab (word f i.val) (x e)) ?_
  intro j
  refine Eq.trans ?_ (b j (fun e => x e.val))
  exact Finset.prod_congr rfl fun e _ => by rw [e.property]

end Holant.Framework.Query
