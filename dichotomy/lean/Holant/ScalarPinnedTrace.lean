import Holant.ClassicalPinned
import Holant.ScalarPlacement

/-! A controlled contraction and its conjugate occupy two independent
tuples of labels. Fixing a reference tuple recovers the exact phase
while preserving the Gram tests of the classical family. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Display.Catalog
open Matrix Channel Cook.Directed ClassicalSum Conditional Change Assembly
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq occupiedTuple

variable {C D σ I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)] [Fintype I] [Fintype J]
  (W : Catalog S L) (H : Physical S) [DecidableEq I] [DecidableEq J]

def joinConfig (A : σ → Type) (s : I → σ) (t : J → σ) :
    Tuple A (Sum.elim s t) ≃ Tuple A s × Tuple A t where
  toFun x := (fst x,snd x)
  invFun x := ClassicalSum.pair x.1 x.2
  left_inv x := funext fun i => by cases i <;> rfl
  right_inv _ := rfl

omit [DecidableEq D] [Nonempty D] in
theorem join_order (s : I → σ) (t : J → σ) :
    Placement.Order (W.place (Sum.elim s t)) ((W.place s).pair (W.place t))
      (joinConfig W.A s t) := by
  let p (c : C) : ((W.place s).pair (W.place t)).bundle.port c ≃
      (W.place (Sum.elim s t)).bundle.port c := {
    toFun := fun
      | .inl ⟨⟨i,_⟩,a⟩ => ⟨⟨Sum.inl i,Finset.mem_univ _⟩,a⟩
      | .inr ⟨⟨j,_⟩,a⟩ => ⟨⟨Sum.inr j,Finset.mem_univ _⟩,a⟩
    invFun := fun
      | ⟨⟨.inl i,_⟩,a⟩ => .inl ⟨⟨i,Finset.mem_univ _⟩,a⟩
      | ⟨⟨.inr j,_⟩,a⟩ => .inr ⟨⟨j,Finset.mem_univ _⟩,a⟩
    left_inv := by rintro (⟨⟨i,_⟩,a⟩ | ⟨⟨j,_⟩,a⟩) <;> rfl
    right_inv := by rintro ⟨⟨i | j,_⟩,a⟩ <;> rfl }
  exact ⟨p,fun x y => Prod.ext (funext fun i => rfl) (funext fun j => rfl)⟩

theorem unsplit {s : I → σ} {t : J → σ} {f : Tuple L s → Tuple L t → ℂ}
    (h : ((W.place s).pair (W.place t)).Allows S (Reader.controlled (W.sectors s) (W.sectors t) f)) :
    (W.family H).has (Sum.elim s t) (fun z => f (fst z) (snd z)) := by
  apply W.shown H
  have hh := (W.join_order s t).move h
  refine Eq.mp (congrArg ((W.place (Sum.elim s t)).Allows S) ?_) hh
  ext x y
  rw [Matrix.submatrix_apply,← prod_diag]
  simp only [diag,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,prod]
  change (∑ a : Tuple L s × Tuple L t, f a.1 a.2 *
    (W.sectors s a.1 (fst x) (fst y) * W.sectors t a.2 (snd x) (snd y))) = _
  change _ = ∑ z : Tuple L (Sum.elim s t), f (fst z) (snd z) * W.sectors (Sum.elim s t) z x y
  rw [← (joinConfig L s t).sum_comp]
  refine Finset.sum_congr rfl fun z _ => congrArg (f (fst z) (snd z) * ·) ?_
  change (∏ i, W.E (s i) (z (.inl i)) (x (.inl i)) (y (.inl i))) *
    (∏ j, W.E (t j) (z (.inr j)) (x (.inr j)) (y (.inr j))) =
      ∏ k, W.E (Sum.elim s t k) (z k) (x k) (y k)
  rw [Fintype.prod_sum_type]
  rfl

end Holant.Pauli.Display.Catalog

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Conditional Gauge Corners Mixing Interpolation Change Assembly Cook.Directed
open ClassicalSum Many.Local
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V] {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] {N : Sites S I (fun _ => D)} (W : N.Selection)
  {E Z : Type} [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
  {U : Z → Type} [∀ z, Fintype (U z)] [∀ z, DecidableEq (U z)]
  (pin : (Σ z,U z) ≃ E × Bool) (s : E → Σ v,I v)
  (Q : ∀ z,U z → Placement C D D) (f : ∀ z,(U z → D) → ℂ)

theorem spectral_paired (H : Physical S) (ht : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ z, Available (Q z) S (f z)) :
    (W.catalog.family H).has (Sum.elim s s)
      (fun z => W.spectral pin s f (ClassicalSum.fst z) * star (W.spectral pin s f (ClassicalSum.snd z))) := by
  have h := Many.Local.tensor_return pin (fun e => N.position (s e)) Q f H ht hf
  have code : Display.Code S (arena (fun e => N.position (s e))) (W.register s) :=
    W.catalog.joint H s
  have hpair := code.read_pair H (M := tensor pin f) h
  rw [Display.diag_adj code.sectors,Display.separate] at hpair
  exact W.catalog.unsplit H (f := fun x y => W.spectral pin s f x * star (W.spectral pin s f y)) hpair

theorem spectral_in_pinned_family (H : Physical S) (ht : Tied pin (fun e => N.position (s e)) Q)
    (hf : ∀ z, Available (Q z) S (f z)) :
    ((W.catalog.family H).withPins.family).has s (W.spectral pin s f) :=
  (W.catalog.family H).pinned_of_paired (W.spectral_paired pin s Q f H ht hf)

end Holant.Pauli.Sites.Selection
