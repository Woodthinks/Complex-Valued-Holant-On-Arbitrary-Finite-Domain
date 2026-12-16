import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mal'tsev transitions for implicit relations

Combinatorial part of the implicit-constraints lemma in §6.1 of the
dichotomy paper. The domains can vary with the position. Positions are
numbered by a bijection so the same proof applies to the entries of a
family of unary maps. A compact witness records all forks (including
diagonal ones) and a seed for every nonempty relation.

The results below concern exact relations, not the cost of obtaining
the initial pinning oracle or computing a compact witness.
-/

set_option autoImplicit false

namespace Holant.Transitions

variable {ι : Type} {D : ι → Type}

/-- A row chooses one element of each sort. -/
abbrev Row (D : ι → Type) := (i : ι) → D i

/-- A family of Mal'tsev operations on the coordinate sorts. -/
structure Malcev (D : ι → Type) where
  op : (i : ι) → D i → D i → D i → D i
  left : ∀ i a b, op i a a b = b
  right : ∀ i a b, op i a b b = a

def mix (m : Malcev D) (x y z : Row D) : Row D :=
  fun i => m.op i (x i) (y i) (z i)

def Stable (m : Malcev D) (S : Set (Row D)) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → mix m x y z ∈ S

def Agree (A : Set ι) (x y : Row D) : Prop :=
  ∀ i ∈ A, x i = y i

def pin (S : Set (Row D)) (A : Set ι) (x : Row D) : Set (Row D) :=
  {y | y ∈ S ∧ Agree A y x}

variable {m : Malcev D} {S T W : Set (Row D)} {x y z : Row D}

/-- Rectangularity even for overlapping projected coordinates. -/
theorem rectangle (hS : Stable m S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {A B : Set ι} (hA : Agree A x y) (hB : Agree B y z) :
    ∃ w ∈ S, Agree A w z ∧ Agree B w x := by
  refine ⟨mix m x y z, hS hx hy hz, ?_, ?_⟩
  · intro i hi
    unfold mix
    rw [hA i hi, m.left]
  · intro i hi
    unfold mix
    rw [hB i hi, m.right]

theorem stable_pin (hS : Stable m S) (A : Set ι) (u : Row D) :
    Stable m (pin S A u) := by
  intro x y z hx hy hz
  refine ⟨hS hx.1 hy.1 hz.1, ?_⟩
  intro i hi
  unfold mix
  rw [hx.2 i hi, hy.2 i hi, hz.2 i hi, m.left]

/-- Feasible values in a coordinate after pinning the coordinates in A. -/
def fiber (S : Set (Row D)) (A : Set ι) (u : Row D) (j : ι) : Set (D j) :=
  {a | ∃ x ∈ pin S A u, x j = a}

theorem fiber_subset_of_overlap (hS : Stable m S) {A : Set ι} {u v : Row D}
    {j : ι} {a : D j} (hu : a ∈ fiber S A u j) (hv : a ∈ fiber S A v j) :
    fiber S A u j ⊆ fiber S A v j := by
  obtain ⟨x, hx, hxj⟩ := hu
  obtain ⟨y, hy, hyj⟩ := hv
  rintro b ⟨z, hz, hzj⟩
  have hA : Agree A z x := fun i hi => (hz.2 i hi).trans (hx.2 i hi).symm
  have hB : Agree {j} x y := by
    intro i hi
    have e : i = j := hi
    subst i
    exact hxj.trans hyj.symm
  obtain ⟨w, hw, hwa, hwb⟩ := rectangle hS hz.1 hx.1 hy.1 hA hB
  exact ⟨w, ⟨hw, fun i hi => (hwa i hi).trans (hy.2 i hi)⟩,
         (hwb j rfl).trans hzj⟩

theorem fibers_equal_of_overlap (hS : Stable m S) {A : Set ι} {u v : Row D}
    {j : ι} {a : D j} (hu : a ∈ fiber S A u j) (hv : a ∈ fiber S A v j) :
    fiber S A u j = fiber S A v j :=
  Set.Subset.antisymm (fiber_subset_of_overlap hS hu hv) (fiber_subset_of_overlap hS hv hu)

theorem stable_fiber (hS : Stable m S) {A : Set ι} {u : Row D} {j : ι}
    {a b c : D j} (ha : a ∈ fiber S A u j) (hb : b ∈ fiber S A u j)
    (hc : c ∈ fiber S A u j) : m.op j a b c ∈ fiber S A u j := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨z, hz, rfl⟩ := hc
  exact ⟨mix m x y z, stable_pin hS A u hx hy hz, rfl⟩

open scoped Classical in
/-- If a fork agrees on B and cannot be made to agree on B ∪ {j},
the restricted sort at j is smaller for every pinning of B ∪ {i}.
This is the descent in domain size used in learning transitions. -/
theorem smaller_fiber (hS : Stable m S) {B : Set ι} {i j : ι}
    {u v : Row D} (hu : u ∈ S) (hv : v ∈ S) (huv : Agree B u v)
    (maximal : ∀ a ∈ S, ∀ b ∈ S, Agree (insert j B) a b →
       a i = u i → b i = v i → False)
    (w : Row D) [Fintype (D j)] :
    (fiber S (insert i B) w j).toFinset.card < Fintype.card (D j) := by
  classical
  have proper : fiber S (insert i B) w j ⊂ Set.univ := by
    refine ⟨Set.subset_univ _, ?_⟩
    intro all
    have self : v j ∈ fiber S (insert i B) v j :=
      ⟨v, ⟨hv, fun _ _ => rfl⟩, rfl⟩
    have common : v j ∈ fiber S (insert i B) w j := all (Set.mem_univ _)
    have other : u j ∈ fiber S (insert i B) w j := all (Set.mem_univ _)
    rw [fibers_equal_of_overlap hS common self] at other
    obtain ⟨z, hz, hzj⟩ := other
    refine maximal u hu z hz.1 ?_ rfl (hz.2 i (Set.mem_insert _ _))
    intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact hzj.symm
    · exact (huv k hk).trans (hz.2 k (Set.mem_insert_of_mem _ hk)).symm
  simpa using Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr proper)

section Ordered

variable [Fintype ι]

abbrev OrderOf (ι : Type) [Fintype ι] := ι ≃ Fin (Fintype.card ι)

def Prefix (o : OrderOf ι) (k : ℕ) (x y : Row D) : Prop :=
  ∀ i, (o i).val < k → x i = y i

def Fork (o : OrderOf ι) (S : Set (Row D)) (i : ι) (a b : D i) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, Prefix o (o i).val u v ∧ u i = a ∧ v i = b

/-- Use the prefix already achieved to identify a fork. -/
theorem row_induction (o : OrderOf ι) (P : Row D → Prop) (hx : x ∈ S)
    (hpx : P x) (hy : y ∈ S)
    (step : ∀ i u, u ∈ S → P u → Fork o S i (u i) (y i) →
      ∃ v ∈ S, P v ∧ Prefix o (o i).val v u ∧ v i = y i) : P y := by
  have go (k : ℕ) (hk : k ≤ Fintype.card ι) :
      ∃ u ∈ S, P u ∧ Prefix o k u y := by
    induction k with
    | zero =>
      exact ⟨x, hx, hpx, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨u, hu, hpu, hpre⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨i, hi⟩ := o.surjective ⟨k, hk⟩
      have hi' : (o i).val = k := congrArg Fin.val hi
      have hf : Fork o S i (u i) (y i) :=
        ⟨u, hu, y, hy, hi'.symm ▸ hpre, rfl, rfl⟩
      obtain ⟨v, hv, hpv, hp, hvi⟩ := step i u hu hpu hf
      refine ⟨v, hv, hpv, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact (hp j (hi'.symm ▸ h)).trans (hpre j h)
      · have eq : j = i := o.injective (Fin.ext (h.trans hi'.symm))
        subst j
        exact hvi
  obtain ⟨v, _, hpv, hp⟩ := go _ le_rfl
  have e : v = y := funext fun i => hp i (o i).isLt
  exact e ▸ hpv

structure Compact (o : OrderOf ι) (W S : Set (Row D)) : Prop where
  sub : W ⊆ S
  seed : S.Nonempty → W.Nonempty
  lift : ∀ i a b, Fork o S i a b → Fork o W i a b

/-- Any invariant relation containing a compact witness of S contains S. -/
theorem Compact.generate {o : OrderOf ι} (hW : Compact o W S)
    (hS : Stable m S) (hT : Stable m T) (hWT : W ⊆ T) : S ⊆ T := by
  intro y hy
  obtain ⟨x, hx⟩ := hW.seed ⟨y, hy⟩
  refine row_induction o (fun u => u ∈ T) (hW.sub hx) (hWT hx) hy ?_
  intro i u hu htu hf
  obtain ⟨v, hv, w, hw, hp, hvi, hwi⟩ := hW.lift _ _ _ hf
  refine ⟨mix m u v w, hS hu (hW.sub hv) (hW.sub hw),
    hT htu (hWT hv) (hWT hw), ?_, ?_⟩
  · intro j hj
    unfold mix
    rw [hp j hj, m.right]
  · unfold mix
    rw [hvi, hwi, m.left]
end Ordered


/-- One table entry for each position and each value of its sort. -/
abbrev Entry (D : ι → Type) (p : Sigma D) := D p.1
abbrev Table (D : ι → Type) := Row (Entry D)

def act (f : Table D) (x : Row D) : Row D := fun i => f ⟨i, x i⟩
def identity (D : ι → Type) : Table D := fun p => p.2
def compose (f g : Table D) : Table D := fun p => f ⟨p.1, g p⟩

/-- The constraint E_X on unary maps. -/
def admissible (X S : Set (Row D)) : Set (Table D) :=
  {f | ∀ x ∈ X, act f x ∈ S}

def onEntries (m : Malcev D) : Malcev (Entry D) where
  op p := m.op p.1
  left p := m.left p.1
  right p := m.right p.1

theorem stable_admissible (hS : Stable m S) (X : Set (Row D)) :
    Stable (onEntries m) (admissible X S) := by
  intro f g h hf hg hh u hu
  exact hS (hf u hu) (hg u hu) (hh u hu)

/-- Precomposition only reindexes inputs, so the compact witness test suffices. -/
theorem precompose {X : Set (Row D)} {U : Set (Table D)}
    [Fintype ι] [∀ i, Fintype (D i)] {e : OrderOf (Sigma D)}
    (hS : Stable m S) (hU : Compact e U (admissible X S)) (g : Table D)
    (test : ∀ f ∈ U, ∀ u ∈ X, act f (act g u) ∈ S) :
    ∀ f ∈ admissible X S, compose f g ∈ admissible X S := by
  let T : Set (Table D) := {f | compose f g ∈ admissible X S}
  have hT : Stable (onEntries m) T := by
    intro f₁ f₂ f₃ h₁ h₂ h₃ u hu
    exact hS (h₁ u hu) (h₂ u hu) (h₃ u hu)
  exact fun _ hf => hU.generate (stable_admissible hS X) hT (fun f h => test f h) hf

section Certification

variable [Fintype ι] {o : OrderOf ι}

/-- The syntactic conditions on a candidate transition. -/
def Moves (o : OrderOf ι) (f : Table D) (i : ι) (a b : D i) : Prop :=
  (∀ j, (o j).val < (o i).val → ∀ c, f ⟨j, c⟩ = c) ∧ f ⟨i, a⟩ = b

theorem fork_transition (hS : Stable m S) {i : ι} {a b : D i}
    (hf : Fork o S i a b) :
    ∃ f ∈ admissible S S, Moves o f i a b := by
  obtain ⟨u, hu, v, hv, hp, ha, hb⟩ := hf
  refine ⟨fun p => m.op p.1 p.2 (u p.1) (v p.1), fun _ hx => hS hx hu hv, ?_, ?_⟩
  · intro j hj c
    change m.op j c (u j) (v j) = c
    rw [hp j hj, m.right]
  · change m.op i a (u i) (v i) = b
    rw [ha, hb, m.left]

/-- There is a candidate for every fork. Nothing here assumes it preserves S. -/
def Covers (o : OrderOf ι) (S : Set (Row D)) (G : Set (Table D)) : Prop :=
  ∀ i a b, Fork o S i a b → ∃ g ∈ G, Moves o g i a b

/-- Once E_X is stable under all the right compositions, it coincides
with the relation of maps preserving S. The proof propagates the stronger
invariant "every map in E_X sends the current row into S". -/
theorem admissible_eq_of_precompose {X : Set (Row D)} {G : Set (Table D)}
    (hX : X ⊆ S) (hne : X.Nonempty) (hc : Covers o S G)
    (hcomp : ∀ g ∈ G, ∀ f ∈ admissible X S, compose f g ∈ admissible X S) :
    admissible X S = admissible S S := by
  have hid : identity D ∈ admissible X S := fun _ hx => hX hx
  refine Set.Subset.antisymm ?_ (fun _ h _ hx => h _ (hX hx))
  intro f hf y hy
  obtain ⟨x, hx⟩ := hne
  let P : Row D → Prop := fun u => ∀ g ∈ admissible X S, act g u ∈ S
  have px : P x := fun _ hg => hg x hx
  suffices h : P y from h f hf
  refine row_induction o P (hX hx) px hy ?_
  intro i u _ pu hfork
  obtain ⟨g, hg, hgpre, hgi⟩ := hc _ _ _ hfork
  have pv : P (act g u) := fun t ht => pu _ (hcomp g hg t ht)
  exact ⟨act g u, pv _ hid, pv, fun j hj => hgpre j hj (u j), hgi⟩

/-- Certification in §6.1. The operation is used in the correctness proof,
while the tests themselves evaluate only the sample and the compact witness. -/
theorem certify [∀ i, Fintype (D i)] {X : Set (Row D)} {G U : Set (Table D)}
    {e : OrderOf (Sigma D)} (hS : Stable m S)
    (hX : X ⊆ S) (hne : X.Nonempty) (hc : Covers o S G)
    (hg : G ⊆ admissible X S) (hU : Compact e U (admissible X S))
    (test : ∀ g ∈ G, ∀ f ∈ U, ∀ u ∈ X, act f (act g u) ∈ S) :
    G ⊆ admissible S S := by
  rw [← admissible_eq_of_precompose hX hne hc
    (fun g h => precompose hS hU g (test g h))]
  exact hg

end Certification
section Sweep

variable [Fintype ι] {o : OrderOf ι} {C : Type}

/-- Interchangeability of two partial assignments meeting the same class.
Later uses include projected tuples and classes of row directions. -/
def ClassExchange (o : OrderOf ι) (S : Set (Row D)) (color : Row D → C) : Prop :=
  ∀ k, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, color a = color b → Prefix o k a c →
    ∃ t ∈ S, Prefix o k b t ∧ color t = color c

/-- Retain one representative of every class seen after expanding a
prefix. The retained rows at the last level have every attainable class.
The rows at a level need only satisfy the stated extension property. -/
theorem representative_sweep {color : Row D → C} (ex : ClassExchange o S color)
    {r : ℕ} (levels : ℕ → Set (Row D))
    (hsub : ∀ k, levels k ⊆ S)
    (extend : ∀ i, r ≤ (o i).val → ∀ u ∈ levels (o i).val, ∀ v ∈ S,
      Prefix o (o i).val u v →
      ∃ a ∈ S, Prefix o ((o i).val + 1) a v ∧
        ∃ b ∈ levels ((o i).val + 1), color a = color b)
    (hx : x ∈ levels r) (hy : y ∈ S) (hp : Prefix o r x y)
    (hr : r ≤ Fintype.card ι) :
    ∃ b ∈ levels (Fintype.card ι), color b = color y := by
  have inv (k : ℕ) (lo : r ≤ k) (hi : k ≤ Fintype.card ι) :
      ∃ u ∈ levels k, ∃ v ∈ S, Prefix o k u v ∧ color v = color y := by
    induction k, lo using Nat.le_induction with
    | base => exact ⟨x,hx,y,hy,hp,rfl⟩
    | succ k hlow ih =>
      obtain ⟨u, hu, v, hv, hpre, hc⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨i, he⟩ := o.surjective ⟨k, hi⟩
      have hki : (o i).val = k := congrArg Fin.val he
      have h := extend i (hki.symm ▸ hlow)
      rw [hki] at h
      obtain ⟨a,ha,hav,b,hb,hab⟩ := h u hu v hv hpre
      obtain ⟨t,ht,hbt,htv⟩ := ex _ a ha b (hsub _ hb) v hv hab hav
      exact ⟨b,hb,t,ht,hbt,htv.trans hc⟩
  obtain ⟨b,hb,v,_,hbv,hv⟩ := inv _ hr le_rfl
  have e : b = v := funext fun i => hbv i (o i).isLt
  exact ⟨b,hb,(congrArg color e).trans hv⟩

/-- Read a row on Q. Q can overlap the prefix. -/
def project (Q : Set ι) (x : Row D) : (i : Q) → D i.val := fun i => x i.val

theorem projection_exchange (hS : Stable m S) (o : OrderOf ι) (Q : Set ι) :
    ClassExchange o S (project Q) := by
  intro k a ha b hb c hc hab hac
  obtain ⟨w,hw,hwb,hwc⟩ :=
    rectangle (A := {i | (o i).val < k}) (B := Q) hS hc ha hb
      (fun i hi => (hac i hi).symm) (fun i hi => congrFun hab ⟨i,hi⟩)
  exact ⟨w,hw,fun i hi => (hwb i hi).symm,funext fun i => hwc _ i.property⟩

/-- A checked transition suffices at each expansion. The resulting
representative may be any retained row with the same projected values. -/
theorem pinning_sweep (hS : Stable m S) (Q : Set ι) {r : ℕ}
    (levels : ℕ → Set (Row D)) (hsub : ∀ k, levels k ⊆ S)
    (expand : ∀ i, r ≤ (o i).val → ∀ u ∈ levels (o i).val, ∀ b,
      Fork o S i (u i) b →
      ∃ f, Moves o f i (u i) b ∧ act f u ∈ S ∧
        ∃ v ∈ levels ((o i).val + 1), project Q (act f u) = project Q v)
    (hx : x ∈ levels r) (hy : y ∈ S) (hp : Prefix o r x y)
    (hr : r ≤ Fintype.card ι) :
    ∃ b ∈ levels (Fintype.card ι), project Q b = project Q y := by
  refine representative_sweep (projection_exchange hS o Q) levels hsub ?_ hx hy hp hr
  intro i hi u hu v hv hpre
  obtain ⟨f,hm,hf,hrp⟩ := expand i hi u hu (v i) ⟨u,hsub _ hu,v,hv,hpre,rfl,rfl⟩
  refine ⟨act f u, hf, ?_, hrp⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
  · exact (hm.1 j h (u j)).trans (hpre j h)
  · have he : j = i := o.injective (Fin.ext h)
    subst j
    exact hm.2

end Sweep



section Descent

variable [Fintype ι] [∀ i, Fintype (D i)] {o : OrderOf ι}

/-- The extra entry records nonemptiness even in arity zero. -/
abbrev SignatureKey (D : ι → Type) := Option ((i : ι) × D i × D i)

def signature (o : OrderOf ι) (S : Set (Row D)) : Set (SignatureKey D) :=
  {k | match k with
    | none => S.Nonempty
    | some ⟨i, a, b⟩ => Fork o S i a b}

noncomputable def potential (o : OrderOf ι) (S : Set (Row D)) : ℕ := by
  classical
  exact (signature o S).toFinset.card

theorem potential_bound (o : OrderOf ι) (S : Set (Row D))
    {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d) :
    potential o S ≤ Fintype.card ι * (d * d) + 1 := by
  classical
  refine (Finset.card_le_univ (signature o S).toFinset).trans ?_
  unfold SignatureKey
  rw [Fintype.card_option, Fintype.card_sigma]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : ι, d * d := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (hd i) (hd i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

/-- A witness uses at most two rows per signature key, including
the empty-coordinate key. This is a size bound for the witness itself. -/
theorem small_compact (o : OrderOf ι) (S : Set (Row D))
    {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d) :
    ∃ W : Finset (Row D), Compact o (↑W) S ∧
      W.card ≤ (Fintype.card ι * (d * d) + 1) * 2 := by
  classical
  let P (k : SignatureKey D) (u v : Row D) : Prop :=
    match k with
    | none => True
    | some ⟨i,a,b⟩ => Prefix o (o i).val u v ∧ u i = a ∧ v i = b
  have find (k : ↥(signature o S)) :
      ∃ u v : Row D, u ∈ S ∧ v ∈ S ∧ P k.val u v := by
    rcases k with ⟨(_ | ⟨i,a,b⟩), h⟩
    · obtain ⟨u, hu⟩ := (show S.Nonempty from h)
      exact ⟨u,u,hu,hu,trivial⟩
    · obtain ⟨u,hu,v,hv,ht⟩ := (show Fork o S i a b from h)
      exact ⟨u,v,hu,hv,ht⟩
  choose l r hlr using find
  let K : Finset ↥(signature o S) := Finset.univ
  let W := K.image l ∪ K.image r
  have hl (k : ↥(signature o S)) : l k ∈ W :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hr (k : ↥(signature o S)) : r k ∈ W :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  refine ⟨W, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (hlr k).1
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (hlr k).2.1
  · intro hn
    exact ⟨_, hl ⟨none, hn⟩⟩
  · intro i a b hf
    let k : ↥(signature o S) := ⟨some ⟨i,a,b⟩, hf⟩
    exact ⟨_, hl k, _, hr k, (hlr k).2.2⟩
  · have hc : K.card = potential o S := by simp [K, potential]
    calc
      W.card ≤ (K.image l).card + (K.image r).card := Finset.card_union_le _ _
      _ ≤ K.card + K.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ _ := by rw [← Nat.mul_two, hc]; exact Nat.mul_le_mul_right _ (potential_bound o S hd)

theorem potential_drop (o : OrderOf ι) (hS : Stable m S) (hT : Stable m T)
    (hst : S ⊂ T) : potential o S < potential o T := by
  classical
  apply Finset.card_lt_card
  apply Set.toFinset_ssubset_toFinset.mpr
  constructor
  · rintro (_ | ⟨i,a,b⟩) h
    · obtain ⟨x,hx⟩ := (show S.Nonempty from h)
      exact (show T.Nonempty from ⟨x,hst.1 hx⟩)
    · obtain ⟨u,hu,v,hv,hp,ha,hb⟩ := (show Fork o S i a b from h)
      exact (show Fork o T i a b from ⟨u,hst.1 hu,v,hst.1 hv,hp,ha,hb⟩)
  · intro h
    have hw : Compact o S T :=
      ⟨hst.1, fun hn => h (a := none) hn, fun i a b hf => h (a := some ⟨i,a,b⟩) hf⟩
    exact hst.2 (hw.generate hT hS (fun _ ha => ha))

omit [Fintype ι] [∀ i, Fintype (D i)] in
/-- At every failed admissibility test, adding the true counterexample
to the sample strictly shrinks the relation of admissible maps. -/
theorem refine_sample {X Y : Set (Row D)} {f : Table D} (h : X ⊆ Y)
    (hf : f ∈ admissible X S) (hx : x ∈ Y) (hfail : act f x ∉ S) :
    admissible Y S ⊂ admissible X S :=
  ⟨fun _ hg _ h₀ => hg _ (h h₀), fun h' => hfail (h' hf x hx)⟩

theorem chain_bound (o : OrderOf ι) {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    {k : ℕ} (R : ℕ → Set (Row D)) (hs : ∀ t, Stable m (R t))
    (hr : ∀ t < k, R (t+1) ⊂ R t) : k ≤ Fintype.card ι * (d * d) + 1 := by
  have decrease (j : ℕ) (hj : j ≤ k) :
      j + potential o (R j) ≤ potential o (R 0) := by
    induction j with
    | zero => rw [Nat.zero_add]
    | succ j ih =>
      have hp := potential_drop o (hs (j+1)) (hs j) (hr j hj)
      have h := ih (Nat.le_of_succ_le hj)
      omega
  exact (Nat.le_add_right k _).trans ((decrease k le_rfl).trans (potential_bound o _ hd))

theorem entry_count {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d) :
    Fintype.card (Sigma D) ≤ Fintype.card ι * d := by
  rw [Fintype.card_sigma]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hsum
  exact hsum

/-- Size bounds on data for a certification round. The candidates
can be selected from the sampled relation by prescribing entries
of a table. Existence uses the unknown operation only in the proof. -/
theorem small_preparation (o : OrderOf ι) (e : OrderOf (Sigma D))
    (hS : Stable m S) {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    {X : Set (Row D)} (hX : X ⊆ S) :
    ∃ G U : Finset (Table D), Covers o S (↑G) ∧ (↑G : Set (Table D)) ⊆ admissible X S ∧
      Compact e (↑U) (admissible X S) ∧ G.card ≤ Fintype.card ι * (d*d) + 1 ∧
      U.card ≤ (Fintype.card ι * d * (d*d) + 1) * 2 := by
  classical
  let P (k : SignatureKey D) (f : Table D) : Prop :=
    match k with
    | none => True
    | some ⟨i,a,b⟩ => Moves o f i a b
  have pick (k : ↥(signature o S)) : ∃ f ∈ admissible X S, P k.val f := by
    rcases k with ⟨(_ | ⟨i,a,b⟩), h⟩
    · exact ⟨identity D, fun _ hx => hX hx, trivial⟩
    · obtain ⟨f,hf,hm⟩ := fork_transition hS (show Fork o S i a b from h)
      exact ⟨f,fun _ hx => hf _ (hX hx),hm⟩
  choose g hg hmove using pick
  let K : Finset ↥(signature o S) := Finset.univ
  obtain ⟨U,hU,hc⟩ := small_compact e (admissible X S) (D := Entry D) (fun p => hd p.1)
  refine ⟨K.image g,U,?_,?_,hU,?_,?_⟩
  · intro i a b hf
    let k : ↥(signature o S) := ⟨some ⟨i,a,b⟩,hf⟩
    exact ⟨g k, Finset.mem_image_of_mem _ (Finset.mem_univ k), hmove k⟩
  · intro f hf
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hf
    exact hg k
  · have hcard : K.card = potential o S := by simp [K, potential]
    exact Finset.card_image_le.trans (hcard.le.trans (potential_bound o S hd))
  · exact hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (entry_count hd)) _))

/-- Explicit upper bound for the number of failed samples at one stage.
There are at most n*d table coordinates, each carrying at most d values. -/
theorem sample_bound (hS : Stable m S) {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    {k : ℕ} (samples : ℕ → Set (Row D))
    (refineAt : ∀ t < k, samples t ⊆ samples (t+1) ∧
       ∃ f ∈ admissible (samples t) S, ∃ u ∈ samples (t+1), act f u ∉ S) :
    k ≤ Fintype.card ι * d * (d * d) + 1 := by
  classical
  have h : ∀ t < k, admissible (samples (t+1)) S ⊂ admissible (samples t) S := by
    intro t ht
    obtain ⟨hsub, f, hf, u, hu, hfail⟩ := refineAt t ht
    exact refine_sample hsub hf hu hfail
  exact (chain_bound (Fintype.equivFin (Sigma D)) (D := Entry D) (fun p => hd p.1)
    (fun t => admissible (samples t) S) (fun _ => stable_admissible hS _) h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (entry_count hd)) _)


/-- A failed check supplies the next sampled row. -/
def Failure (S X : Set (Row D)) (G U : Set (Table D)) (y : Row D) : Prop :=
  ∃ g ∈ G, ∃ f ∈ U, ∃ u ∈ X, y = act g u ∧ act f y ∉ S

/-- A sequence records only counterexamples actually found by a test. -/
inductive Refinements (S : Set (Row D)) (G U : Set (Row D) → Set (Table D)) :
    Set (Row D) → ℕ → Set (Row D) → Prop where
  | refl (X) : Refinements S G U X 0 X
  | step {X y k Y} (h : Failure S X (G X) (U X) y)
      (tail : Refinements S G U (insert y X) k Y) : Refinements S G U X (k+1) Y

/-- Arbitrary proposals and compact witnesses can be used at each
round. A failed test adds one row. Within the stated number of failures,
all tests pass and every proposed transition preserves the entire relation. -/
theorem certification_terminates (o : OrderOf ι) (e : OrderOf (Sigma D))
    (hS : Stable m S) {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    (G U : Set (Row D) → Set (Table D))
    (prepare : ∀ X ⊆ S, X.Nonempty → Covers o S (G X) ∧
       G X ⊆ admissible X S ∧ Compact e (U X) (admissible X S))
    {X : Set (Row D)} (hX : X ⊆ S) (hne : X.Nonempty) :
    ∃ k ≤ Fintype.card ι * d * (d * d) + 1, ∃ Y ⊆ S,
      Refinements S G U X k Y ∧ (∀ y, ¬Failure S Y (G Y) (U Y) y) ∧
      Covers o S (G Y) ∧ G Y ⊆ admissible S S := by
  classical
  have run (n : ℕ) (Z : Set (Row D)) (hz : Z ⊆ S) (hn : Z.Nonempty)
      (hle : potential e (admissible Z S) ≤ n) :
      ∃ k ≤ n, ∃ Y ⊆ S, Refinements S G U Z k Y ∧
        (∀ y, ¬Failure S Y (G Y) (U Y) y) ∧ Covers o S (G Y) ∧ G Y ⊆ admissible S S := by
    induction n using Nat.strongRecOn generalizing Z with
    | ind n ih =>
      obtain ⟨hc, hg, hw⟩ := prepare Z hz hn
      by_cases hpass : ∀ y, ¬Failure S Z (G Z) (U Z) y
      · refine ⟨0, Nat.zero_le _, Z, hz, .refl Z, hpass, hc,
          certify hS hz hn hc hg hw ?_⟩
        intro g hg' f hf u hu
        by_contra h
        exact hpass (act g u) ⟨g,hg',f,hf,u,hu,rfl,h⟩
      obtain ⟨y, hy⟩ := Classical.byContradiction
        (fun h : ¬ ∃ y, Failure S Z (G Z) (U Z) y => hpass (fun y hf => h ⟨y,hf⟩))
      have hyS : y ∈ S := by
        obtain ⟨g,hg',_,_,u,hu,rfl,_⟩ := hy
        exact hg hg' _ hu
      have drop : admissible (insert y Z) S ⊂ admissible Z S := by
        obtain ⟨_,_,f,hf,_,_,_,hbad⟩ := hy
        exact refine_sample (Set.subset_insert _ _) (hw.sub hf) (Set.mem_insert _ _) hbad
      have lt := Nat.lt_of_lt_of_le (potential_drop e (stable_admissible hS _)
        (stable_admissible hS _) drop) hle
      obtain ⟨k,hk,Y,hY,hpath,rest⟩ :=
        ih _ lt (insert y Z) (Set.insert_subset hyS hz) ⟨y,Set.mem_insert _ _⟩ le_rfl
      exact ⟨k+1,Nat.lt_of_le_of_lt hk lt,Y,hY,.step hy hpath,rest⟩
  refine run _ X hX hne ((potential_bound e _ (D := Entry D) (fun p => hd p.1)).trans ?_)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (entry_count hd)) _

end Descent


end Holant.Transitions
