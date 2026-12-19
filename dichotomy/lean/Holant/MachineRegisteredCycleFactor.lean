import Holant.MachinePureProduct
import Holant.ScalarCoverPartition
import Holant.ClassicalWalk

/-! Separating the local rank-one cuts of one registered cycle over the
evaluation field. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.RegisteredCycle
open scoped Classical

private def rangeEquiv {X Y : Type} (e : X ↪ Y) : X ≃ Set.range e :=
  Equiv.ofBijective (fun x => ⟨e x,⟨x,rfl⟩⟩) (by
    constructor
    · intro x y h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)

variable {I J A K : Type} [Fintype J] [Field K]
  (ends : J × Bool ↪ I)

abbrev Remaining := {i : I // i ∉ Set.range ends}

def join (u : Remaining ends → A) (z : J → A × A) (i : I) : A :=
  if hi : i ∈ Set.range ends then
    let p := (rangeEquiv ends).symm ⟨i,hi⟩
    if p.2 then (z p.1).2 else (z p.1).1
  else u ⟨i,hi⟩

theorem join_pair (u : Remaining ends → A) (z : J → A × A) (j : J) (b : Bool) :
    join ends u z (ends (j,b)) = if b then (z j).2 else (z j).1 := by
  have hi : ends (j,b) ∈ Set.range ends := ⟨(j,b),rfl⟩
  unfold join
  rw [dite_eq_left hi, show (⟨ends (j,b),hi⟩ : Set.range ends) = rangeEquiv ends (j,b) from rfl,
    Equiv.symm_apply_apply]

theorem join_other (u : Remaining ends → A) (z : J → A × A) (i : Remaining ends) :
    join ends u z i.val = u i := dite_eq_right i.property

theorem join_restore (x : I → A) :
    join ends (fun i => x i.val) (fun j => (x (ends (j,false)),x (ends (j,true)))) = x := by
  funext i
  by_cases h : i ∈ Set.range ends
  · obtain ⟨⟨j,b⟩,rfl⟩ := h
    rw [join_pair]
    cases b <;> rfl
  · exact join_other ends _ _ ⟨i,h⟩

/-- A cut is rank one with the supplied pair factor when changing just its
two positions satisfies this multiplication identity. -/
def PairCut (f : (I → A) → K) (M : Matrix A A K) (j : J) : Prop :=
  ∀ x y, (∀ i, (∀ b : Bool, i ≠ ends (j,b)) → x i = y i) →
    f x * M (y (ends (j,false))) (y (ends (j,true))) =
      f y * M (x (ends (j,false))) (x (ends (j,true)))

omit [Fintype J] in
theorem pairCut_of_factor {f : (I → A) → K} {M : Matrix A A K} {j : J}
    (c : ({i : I // ∀ b : Bool, i ≠ ends (j,b)} → A) → K)
    (hc : ∀ x, f x = c (fun i => x i.val) * M (x (ends (j,false))) (x (ends (j,true)))) :
    PairCut ends f M j := by
  intro x y h
  rw [hc x, hc y, show (fun i : {i : I // ∀ b : Bool, i ≠ ends (j,b)} => x i.val) =
      (fun i => y i.val) from funext fun i => h i.val i.property]
  exact mul_right_comm _ _ _

/-- Local pure pairs are extracted simultaneously over the residue
field. The remaining factor still depends only on the other positions. -/
theorem simultaneous (f : (I → A) → K) (M : J → Matrix A A K)
    (cuts : ∀ j, PairCut ends f (M j) j) (live : ∀ j, ∃ a b, M j a b ≠ 0) :
    ∃ g : (Remaining ends → A) → K, ∀ x,
      f x = g (fun i => x i.val) * ∏ j, M j (x (ends (j,false))) (x (ends (j,true))) := by
  choose a b hab using live
  let W (j : J) (t : A × A) := M j t.1 t.2
  have hs : CutProduct.Separate (fun u z => f (join ends u z)) W := by
    intro j u x y hh
    have h : ∀ i, (∀ b : Bool, i ≠ ends (j,b)) → join ends u x i = join ends u y i := by
      intro i hi
      by_cases ij : i ∈ Set.range ends
      · obtain ⟨⟨k,t⟩,rfl⟩ := ij
        have hk : k ≠ j := fun e => hi t (congrArg (fun k => ends (k,t)) e)
        rw [join_pair,join_pair,hh k hk]
      · exact (join_other ends _ _ ⟨i,ij⟩).trans (join_other ends _ _ ⟨i,ij⟩).symm
    simpa only [W,join_pair,Bool.false_eq_true,↓reduceIte] using cuts j _ _ h
  refine ⟨fun u => f (join ends u fun j => (a j,b j)) / ∏ j, W j (a j,b j),?_⟩
  intro x
  simpa only [W,join_restore] using CutProduct.split hs (fun j => (a j,b j)) hab
    (fun i : Remaining ends => x i.val) (fun j => (x (ends (j,false)),x (ends (j,true))))

section Contraction

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
  {m : ℕ} (wire : Fin (m+1) ↪ E) (site : Fin (m+1) → V)

abbrev OtherWire := {e : E // e ∉ Set.range wire}

/-- Each local factor can contribute several visits to the same cycle.
The site sum leaves the trace of that cycle as one factor. -/
theorem contraction (f : V → (E → A) → K) (g : V → (OtherWire wire → A) → K)
    (M : Fin (m+1) → Matrix A A K)
    (hf : ∀ x v, f v x = g v (fun e => x e.val) *
      ∏ j : {i // site i = v}, M j.val (x (wire j.val)) (x (wire (finRotate _ j.val)))) :
    (∑ x, ∏ v, f v x) = (∑ y, ∏ v, g v y) * (List.ofFn M).prod.trace := by
  let e : (Σ v, {i // site i = v}) ≃ Fin (m+1) :=
    ⟨fun p => p.2.val, fun i => ⟨site i,⟨i,rfl⟩⟩,
      fun ⟨v,i,h⟩ => by subst v; rfl, fun _ => rfl⟩
  let selected := {q : E // ¬ q ∉ Set.range wire}
  let j : Fin (m+1) ≃ selected := (rangeEquiv wire).trans (Equiv.subtypeEquivRight (fun _ => not_not.symm))
  let term (p : Σ v, {i // site i = v}) (z : selected → A) :=
    M p.2.val (z (j p.2.val)) (z (j (finRotate _ p.2.val)))
  rw [ClassicalSum.Block.split_site_assignment_sum (D := fun _ => A)
      (J := fun v => {i // site i = v}) (fun q => q ∉ Set.range wire) f g term hf]
  congr 1
  rw [← ClassicalSum.Cycle.cycle_product]
  refine Fintype.sum_equiv (Equiv.arrowCongr j.symm (Equiv.refl A)) _ _ fun z => ?_
  exact Fintype.prod_equiv e _ _ fun p => rfl

theorem trace_ne_zero (f : V → (E → A) → K) (g : V → (OtherWire wire → A) → K)
    (M : Fin (m+1) → Matrix A A K)
    (hf : ∀ x v, f v x = g v (fun e => x e.val) *
      ∏ j : {i // site i = v}, M j.val (x (wire j.val)) (x (wire (finRotate _ j.val))))
    (live : (∑ x, ∏ v, f v x) ≠ 0) :
    (List.ofFn M).prod.trace ≠ 0 :=
  right_ne_zero_of_mul (contraction wire site f g M hf ▸ live)

end Contraction
end Holant.Oracle.Transfer.RegisteredCycle
