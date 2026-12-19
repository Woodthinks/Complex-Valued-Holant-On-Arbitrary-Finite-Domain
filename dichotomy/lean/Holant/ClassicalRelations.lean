import Holant.ClassicalGram
import Holant.ClassicalRationalDeformation

/-!
# Residue relations for the direction sweep

Intersect the characteristic-zero Gram support with two copies of
the surviving row set. This one relation yields the operation required
in the sweep, including stability of the active set. Different stages
need not use the same simultaneous operation.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Transitions
open scoped Classical

attribute [local instance] tupleSort

variable {σ I A K : Type} {D : σ → Type} [CommRing A] [Field K] [Fintype K]
  [∀ t, Fintype (D t)] [Fintype I] {s : I → σ}

theorem common [Fintype σ] {p : ℕ} [CharP K p] (T : Tables A D) (ρ : A →+* K)
    (hp : ∀ t, Fintype.card (D t) < p) (hr : T.RectangularTables)
    {S : Set (Tuple D s)} (h : T.Realizes ρ s S) :
    ∃ m : Malcev D, Stable (reindex m s) S := by
  obtain ⟨m,hm⟩ := simultaneous T ρ hp hr (fun _ : Unit => I)
    (fun _ => s) (fun _ => S) (fun _ => h)
  exact ⟨m,hm ()⟩

namespace Family

variable (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K) {p : ℕ} [CharP K p]
  (hφ : Function.Injective φ) (hp : ∀ t, Fintype.card (D t) < p)
  [DecidableEq I] {f : Tuple D s → A}

include hp in
theorem live_rows (hf : (C.integral φ).has s f) (i : I) :
    (C.integral φ).Realizes ρ s (active (rows i (ρ ∘ f))) :=
  (C.integral φ).quantify ρ hp ((C.integral φ).support ρ hf) i

def rowPair (s : I → σ) (f : Tuple D s → A) (i : I) :
    Set (Tuple D (Sum.elim s s)) :=
  {p | gramRelation ρ φ (rows i f) (fst p) (snd p)}

include hp in
theorem rowPair_available (hf : (C.integral φ).has s f) (i : I) :
    (C.integral φ).Realizes ρ (Sum.elim s s) (rowPair φ ρ s f i) := by
  let T := C.integral φ
  let S := active (rows i (ρ ∘ f))
  have hs : T.Realizes ρ s S := C.live_rows φ ρ hp hf i
  have hx := T.pullback ρ (Sum.elim s s) Sum.inl S hs
  have hy := T.pullback ρ (Sum.elim s s) Sum.inr S hs
  have hz : T.Realizes ρ (Sum.elim s s)
      {x | gram (rows i (φ ∘ f) (fst x)) (rows i (φ ∘ f) (snd x)) ≠ 0} := by
    refine ⟨_,C.gram_indicator φ hf i,?_⟩
    intro x
    simp [apply_ite]
  exact T.intersection ρ hx (T.intersection ρ hy hz)

variable [Fintype σ] [IsDomain A] [DecidableEq K] (ν : RowTestSupply ρ)

omit [Fintype K] [DecidableEq K] in
theorem survives_nat {b : ℕ} (hb : b < p) (n : ℕ) (hn : 0 < n) (hle : n ≤ b) :
    (n : K) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff K p]
  exact fun h => (hle.trans_lt hb).not_ge (Nat.le_of_dvd hn h)

include hp hφ ν in
theorem direction_classes (hf : (C.integral φ).has s f) (i : I)
    {order : List (D (s i))} (all : ∀ x, x ∈ order) :
    ∃ m : Malcev (D ∘ s),
      Congruence m (active (rows i (ρ ∘ f))) (colorOf order (rows i (ρ ∘ f))) := by
  have hc := C.cone_rows hf i
  have ht : Gram.Test (rows i (φ ∘ f)) :=
    hc _ (fun _ h => by simpa only [pow_one] using h 1 Nat.one_pos)
  obtain ⟨m,hm⟩ := common _ ρ hp (C.rectangles φ hφ) (C.rowPair_available φ ρ hp hf i)
  refine ⟨reindex m s,directions_congruence ρ φ hφ all (rows i f)
    (Gram.dichotomy ht) ?_ _ ?_⟩
  · rintro x y ⟨z,hx,hy⟩
    have tr {u : A} (h : ρ u ≠ 0) : φ u ≠ 0 :=
      fun e => h (by rw [hφ (e.trans (map_zero φ).symm),map_zero])
    exact ν (rows i f) φ hφ hc (survives_nat (K := K) (hp (s i))) ⟨z,tr hx,tr hy⟩
  · intro x y z u v w hx hy hz
    exact hm (x := pair x u) (y := pair y v) (z := pair z w) hx hy hz

omit [Fintype σ] [IsDomain A] [Fintype K] in
include hφ in
theorem few (hf : (C.integral φ).has s f) (i : I) (order : List (D (s i))) :
    FewColors (active (rows i (ρ ∘ f))) (colorOf order (rows i (ρ ∘ f)))
      (Fintype.card (D (s i))) := by
  have ht : Gram.Test (rows i (φ ∘ f)) :=
    C.cone_rows hf i _ (fun _ h => by simpa only [pow_one] using h 1 Nat.one_pos)
  exact palette_bound ρ φ hφ order (rows i f) (Gram.dichotomy ht)

def residue (s : I → σ) (g : Tuple D s → K) : Prop :=
  ∃ f, (C.integral φ).has s f ∧ g = ρ ∘ f

omit [Fintype σ] [Fintype K] [IsDomain A] [DecidableEq K] in
theorem sum_residue {g : Tuple D s → K} (hg : C.residue φ ρ s g) (i : I) :
    C.residue φ ρ s (sumAt i g) := by
  obtain ⟨f,hf,rfl⟩ := hg
  refine ⟨_,(C.integral φ).sum hf i,?_⟩
  funext x
  simp only [sumAt,partialSum,rows,Function.comp_apply,map_sum]

include hp hφ ν in
theorem admits (L : Learning.Catalog (D ∘ s)) : Admits L (C.residue φ ρ s) := by
  refine ⟨fun h => C.sum_residue φ ρ h,?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    obtain ⟨m,hm⟩ := common _ ρ hp (C.rectangles φ hφ) ((C.integral φ).support ρ hf)
    exact ⟨reindex m s,hm⟩
  · rintro _ ⟨f,hf,rfl⟩ i
    exact C.direction_classes φ ρ hφ hp ν hf i (L.full i)

omit [Fintype σ] [Fintype K] [IsDomain A] in
include hφ in
theorem residue_few {g : Tuple D s → K} (hg : C.residue φ ρ s g) (i : I)
    (order : List (D (s i))) :
    FewColors (active (rows i g)) (colorOf order (rows i g)) (Fintype.card (D (s i))) := by
  obtain ⟨f,hf,rfl⟩ := hg
  exact C.few φ ρ hφ hf i order

end Family

end Holant.ClassicalSum

