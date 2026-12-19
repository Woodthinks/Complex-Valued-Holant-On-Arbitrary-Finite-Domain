import Holant.ScalarDisplay

/-! Physical unaries for all factors of a full classical table. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Pauli.Display
open Matrix Finset Channel Cook.Directed ClassicalSum Interpolation
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D σ I J X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)] [Fintype I] [Fintype J]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {P : Placement C D X} {Q : Placement C D Y} {E : I → Op X} {F : J → Op Y}


namespace Catalog
attribute [local instance] tupleSort Family.tupleEq occupiedTuple
variable (W : Catalog S L) (H : Physical S) [DecidableEq I]
    {s : I → σ} {f : Tuple L s → ℂ}

theorem realized (hf : (W.family H).has s f) :
    (W.place s).Allows S (diag (W.sectors s) f) := by
  apply display_closure (M := {g | W.Has s g}) _ hf
  intro g hg
  exact hg

theorem unaries [Nonempty (Tuple L s)] (i : I) (hf : (W.family H).has s f)
    (h : Scalar.Single i f) (hn : ∀ x, f x ≠ 0) :
    ∃ g : L (s i) → ℂ, (W.P (s i)).Allows S (diag (W.E (s i)) g) ∧
      (∀ j, g j ≠ 0) ∧ ∀ x, f x = g (x i) := by
  obtain ⟨z⟩ := ‹Nonempty (Tuple L s)›
  let g (a : L (s i)) := f (Function.update z i a)
  have he (x : Tuple L s) : f x = g (x i) :=
    h _ _ (by simp)
  refine ⟨g,?_,fun _ => hn _,he⟩
  have hr : Reads S (W.place s) (W.sectors s) (W.P (s i)) (W.E (s i)) (fun x => x i) :=
    W.watch H s i
  apply hr.push H (W.joint H s) (W.code _)
  · exact fun a => ⟨Function.update z i a,Function.update_self i a z⟩
  change (W.place s).Allows S (diag (W.sectors s) (fun x => g (x i)))
  rw [← funext he]
  exact W.realized H hf

theorem product [Nonempty I] [Nonempty (Tuple L s)]
    (hf : (W.family H).has s f) (h : Scalar.Full f) :
    ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ Scalar.cost (Fintype.card (Tuple L s)) ^ Fintype.card I)
      (g : ∀ i, L (s i) → ℂ),
      (∀ i, (W.P (s i)).Allows S (diag (W.E (s i)) (g i))) ∧
      (∀ i j, g i j ≠ 0) ∧ ∀ x, f x ≠ 0 → f x ^ n = ∏ i, g i (x i) := by
  obtain ⟨n,hn,hb,u,hu⟩ := Scalar.full_product hf h
  choose g hg he hv using fun i => W.unaries H i (hu.1 i) (hu.2.1 i) (hu.2.2.1 i)
  refine ⟨n,hn,hb,g,hg,he,fun x hx => ?_⟩
  rw [hu.2.2.2 x hx]
  exact prod_congr rfl fun i _ => hv i x

end Catalog
end Holant.Pauli.Display
