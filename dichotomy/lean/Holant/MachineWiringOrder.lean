import Holant.MachineWiringMatching

/-!
# Transporting the original matching sum to a numbered register

The set of vertices, every incidence list and the wire set are
numbered independently. Slot alphabets may also be renamed. The
resulting register computes the sum with each original matching
condition enforced exactly once.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.Matching
attribute [local instance] portFinite
variable {V E k : Type} {I : V → Type} {A : ∀ v, I v → Type} {D : E → Type}
  (p : (Σ v, I v) ≃ (Σ _ : E, Bool))
  (u : ∀ v i, A v i ≃ D (p ⟨v,i⟩).1) {v n : ℕ} {r : Fin v → ℕ}
  (a : Fin v ≃ V) (j : ∀ t, Fin (r t) ≃ I (a t)) (w : E ≃ Fin n)
  {F : Fin n → Type} (s : ∀ e, D e ≃ F (w e))

def number : Wiring r n :=
  ((Equiv.sigmaCongr a j).trans p).trans (Equiv.sigmaCongr w (fun _ => Equiv.refl Bool))

def relabel : (∀ e, D e) ≃ (∀ i, F i) :=
  (Equiv.piCongrRight s).trans (Equiv.piCongrLeft F w)

theorem relabel_eq (x : ∀ e, D e) (e : E) :
    relabel w s x (w e) = s e (x e) := by
  simp [relabel]

def view (t : Fin v) :
    (∀ i, A (a t) i) ≃ State (number p a j w) F t :=
  ((Equiv.piCongrLeft (A (a t)) (j t)).symm.trans
    (Equiv.piCongrRight fun i =>
      (u (a t) (j t i)).trans (s (p ⟨a t,j t i⟩).1)))

theorem agrees (x : ∀ e, D e) (t : Fin v) :
    view p u a j w s t (row p u x (a t)) = read (number p a j w) (relabel w s x) t := by
  funext i
  let e := (p ⟨a t,j t i⟩).1
  change s e (u (a t) (j t i) ((u (a t) (j t i)).symm (x e))) =
    relabel w s x (w e)
  rw [Equiv.apply_symm_apply,relabel_eq]

variable (f : ∀ v, (∀ i, A v i) → k)
def ordered (t : Fin v) : State (number p a j w) F t → k :=
  f (a t) ∘ (view p u a j w s t).symm

variable [Fintype V] [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)]
  [∀ i, Fintype (F i)] [Field k]

theorem products :
    (∑ x, ∏ l, f l (row p u x l)) =
      eval (number p a j w) (ordered p u a j w s f) := by
  apply Fintype.sum_equiv (relabel w s)
  intro x
  rw [← a.prod_comp (fun l => f l (row p u x l))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [ordered,Function.comp_apply,← agrees,Equiv.symm_apply_apply]

variable [DecidableEq V] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [∀ v i, Fintype (A v i)] [∀ e, DecidableEq (D e)]

theorem contraction :
    (∑ z : States A, (∏ l, f l (z l)) *
      ∏ e, if endpoints p u z e true = endpoints p u z e false then (1 : k) else 0) =
      eval (number p a j w) (ordered p u a j w s f) :=
  (filter p u (fun z => ∏ l, f l (z l))).trans (products p u a j w s f)

end Holant.Quadratic.Mixed.Matching
