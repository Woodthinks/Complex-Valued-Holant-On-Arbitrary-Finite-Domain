import Holant.Transitions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Integral support indicators and simultaneous Mal'tsev operations

The hypotheses are the table operations on classical registers and the
cross-ratio power identity before reduction. Coordinates can have distinct
sorts. Projection is performed one coordinate at a time with its old
slot left free. Thus a characteristic bound on the size of one sort is
sufficient, independently of the number of quantified variables.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open scoped Classical

variable {σ I J : Type} {D : σ → Type} {A K : Type}
  [CommRing A] [Field K] [∀ s, Fintype (D s)]

abbrev Tuple (D : σ → Type) (s : I → σ) := Row (D ∘ s)

/-- A family of classical tables with the allowable wiring operations.
The map on the coordinates in pull may identify positions. -/
structure Tables (A : Type) [CommRing A] (D : σ → Type) [∀ s, Fintype (D s)] where
  has : {I : Type} → (s : I → σ) → (Tuple D s → A) → Prop
  one : ∀ {I : Type} [Fintype I] (s : I → σ), has s (fun _ => 1)
  mul : ∀ {I : Type} [Fintype I] {s : I → σ} {f g}, has s f → has s g →
    has s (fun x => f x * g x)
  pull : ∀ {I J : Type} [Fintype I] [Fintype J] (s : J → σ) (k : I → J)
    {f : Tuple D (s ∘ k) → A}, has (s ∘ k) f → has s (fun x => f fun i => x (k i))
  sum : ∀ {I : Type} [Fintype I] [DecidableEq I] {s : I → σ} {f}, has s f →
    ∀ i, has s (fun x => ∑ a : D (s i), f (Function.update x i a))

/-- Three occupied corners force the fourth, with a root of unity
as their cross ratio. The exponent can vary with the corners. -/
def PowerRect {I : Type} {E : I → Type} (f : Row E → A) : Prop :=
  ∀ (B : Set I) (x y z : Row E), f x ≠ 0 → f y ≠ 0 → f z ≠ 0 →
    Agree B x y → Agree Bᶜ y z →
    ∃ w, Agree B w z ∧ Agree Bᶜ w x ∧ ∃ n : ℕ, n ≠ 0 ∧
      (f x * f z)^n = (f y * f w)^n

def Rectangular {I : Type} {E : I → Type} (S : Set (Row E)) : Prop :=
  ∀ (B : Set I), ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Agree B x y → Agree Bᶜ y z →
    ∃ w ∈ S, Agree B w z ∧ Agree Bᶜ w x

/-- Reduction preserves every three-corner completion. -/
theorem reduce_rectangular {E : I → Type} (ρ : A →+* K) {f : Row E → A}
    (h : PowerRect f) : Rectangular {x | ρ (f x) ≠ 0} := by
  intro B x hx y hy z hz hxy hyz
  have unit (v : Row E) (hv : ρ (f v) ≠ 0) : f v ≠ 0 :=
    fun e => hv (by rw [e,map_zero])
  obtain ⟨w,hwz,hwx,n,hn,he⟩ := h B x y z (unit x hx) (unit y hy) (unit z hz) hxy hyz
  refine ⟨w,?_,hwz,hwx⟩
  change ρ (f w) ≠ 0
  intro hw
  have hh := congrArg ρ he
  rw [map_pow,map_pow,map_mul,map_mul,hw,mul_zero,zero_pow hn] at hh
  exact pow_ne_zero n (mul_ne_zero hx hz) hh

namespace Tables

variable (L : Tables A D) (ρ : A →+* K) {s : I → σ}

def Realizes (s : I → σ) (S : Set (Tuple D s)) : Prop :=
  ∃ f, L.has s f ∧ ∀ x, ρ (f x) = if x ∈ S then 1 else 0

def RectangularTables : Prop :=
  ∀ {I : Type} [Fintype I] {s : I → σ} {f}, L.has s f → PowerRect f

variable [Fintype I]

theorem powers {f : Tuple D s → A} (hf : L.has s f) (n : ℕ) :
    L.has s (fun x => (f x)^n) := by
  induction n with
  | zero => simpa using L.one s
  | succ n ih =>
    simp only [pow_succ]
    exact L.mul ih hf

theorem top (s : I → σ) : L.Realizes ρ s Set.univ :=
  ⟨_,L.one s,fun x => by simp⟩

theorem intersection {S T : Set (Tuple D s)}
    (hS : L.Realizes ρ s S) (hT : L.Realizes ρ s T) : L.Realizes ρ s (S ∩ T) := by
  obtain ⟨f,hf,he⟩ := hS
  obtain ⟨g,hg,hh⟩ := hT
  refine ⟨_,L.mul hf hg,?_⟩
  intro x
  rw [map_mul,he,hh]
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs,ht]

theorem conjunction {Λ : Type} [Fintype Λ] (R : Λ → Set (Tuple D s))
    (h : ∀ t, L.Realizes ρ s (R t)) : L.Realizes ρ s {x | ∀ t, x ∈ R t} := by
  have hm (B : Finset Λ) : L.Realizes ρ s {x | ∀ t ∈ B, x ∈ R t} := by
    induction B using Finset.induction_on with
    | empty => simpa using L.top ρ s
    | insert t B _ ih =>
      have he : {x | ∀ u ∈ insert t B, x ∈ R u} =
          R t ∩ {x | ∀ u ∈ B, x ∈ R u} := by ext; simp
      rw [he]
      exact L.intersection ρ (h t) ih
  simpa using hm Finset.univ

theorem pullback [Fintype J] (s : J → σ) (k : I → J)
    (S : Set (Tuple D (s ∘ k))) (h : L.Realizes ρ (s ∘ k) S) :
    L.Realizes ρ s {x | (fun i => x (k i)) ∈ S} := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,L.pull s k hf,fun _ => he _⟩

theorem indicator_rectangular (hr : L.RectangularTables)
    {S : Set (Tuple D s)} (h : L.Realizes ρ s S) : Rectangular S := by
  obtain ⟨f,hf,he⟩ := h
  have heq : S = {x | ρ (f x) ≠ 0} := by
    ext x
    simp [he]
  rw [heq]
  exact reduce_rectangular ρ (hr hf)

variable [Fintype K]

theorem support {f : Tuple D s → A} (hf : L.has s f) :
    L.Realizes ρ s {x | ρ (f x) ≠ 0} := by
  refine ⟨_,L.powers hf (Fintype.card K - 1),?_⟩
  intro x
  rw [map_pow]
  by_cases h : ρ (f x) = 0
  · have hn := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))
    simp [h,zero_pow hn.ne']
  · simp [h,FiniteField.pow_card_sub_one_eq_one _ h]

variable {p : ℕ} [CharP K p]

/-- One existential quantifier counts at most the size of its own sort. -/
theorem quantify [DecidableEq I] (hp : ∀ t, Fintype.card (D t) < p)
    {S : Set (Tuple D s)} (h : L.Realizes ρ s S) (i : I) :
    L.Realizes ρ s {x | ∃ a : D (s i), Function.update x i a ∈ S} := by
  obtain ⟨f,hf,he⟩ := h
  apply Eq.mp _ (L.support ρ (L.sum hf i))
  congr 1
  ext x
  let U := Finset.univ.filter fun a : D (s i) => Function.update x i a ∈ S
  have hb := (Finset.card_le_univ U).trans_lt (hp (s i))
  have heq : ρ (∑ a : D (s i), f (Function.update x i a)) = (U.card : K) := by
    rw [map_sum]
    simp only [he]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hz : (U.card : K) ≠ 0 ↔ U.Nonempty := by
    rw [Ne,CharP.cast_eq_zero_iff K p,← Finset.card_pos]
    constructor
    · intro hd
      exact Nat.pos_of_ne_zero fun e => hd (by rw [e]; exact dvd_zero _)
    · intro hpos hd
      exact hb.not_ge (Nat.le_of_dvd hpos hd)
  change ρ (∑ a : D (s i), f (Function.update x i a)) ≠ 0 ↔ _
  rw [heq,hz]
  simp [U,Finset.Nonempty]

/-- Forget coordinates in B while keeping the same ambient row type. -/
def hide {I : Type} {E : I → Type} (B : Finset I) (S : Set (Row E)) : Set (Row E) :=
  {x | ∃ y ∈ S, ∀ i ∉ B, x i = y i}

omit [∀ s, Fintype (D s)] [Fintype I] in
theorem hide_insert [DecidableEq I] {S : Set (Tuple D s)} (B : Finset I) (i : I) :
    hide (insert i B) S = {x | ∃ a : D (s i), Function.update x i a ∈ hide B S} := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨y i,y,hy,?_⟩
    intro j hj
    by_cases e : j = i
    · subst j
      simp
    · rw [Function.update_of_ne e]
      exact h j (by simp [e,hj])
  · rintro ⟨a,y,hy,h⟩
    refine ⟨y,hy,?_⟩
    intro j hj
    obtain ⟨hne,hn⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
    simpa [Function.update_of_ne hne] using h j hn

theorem projection (hp : ∀ t, Fintype.card (D t) < p) {S : Set (Tuple D s)}
    (h : L.Realizes ρ s S) (B : Finset I) : L.Realizes ρ s (hide B S) := by
  induction B using Finset.induction_on with
  | empty =>
    have he : hide ∅ S = S := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        have e : x = y := funext fun i => he i (by simp)
        exact e.symm ▸ hy
      · exact fun hx => ⟨x,hx,fun _ _ => rfl⟩
    rw [he]
    exact h
  | insert i B _ ih =>
    rw [hide_insert]
    exact L.quantify ρ hp ih i

/-- Rectangularity on any two projections. Coordinates may overlap or be
absent from both projections. -/
theorem projected_rectangle (hp : ∀ t, Fintype.card (D t) < p) (hr : L.RectangularTables)
    {S : Set (Tuple D s)} (h : L.Realizes ρ s S) (B C : Set I)
    {x y z : Tuple D s} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : Agree B x y) (hyz : Agree C y z) :
    ∃ w ∈ S, Agree B w z ∧ Agree C w x := by
  let U := ((B ∪ C)ᶜ).toFinset
  have emb : S ⊆ hide U S := fun t ht => ⟨t,ht,fun _ _ => rfl⟩
  let z' : Tuple D s := fun i => if i ∈ B then z i else y i
  have he (i : I) (hi : i ∉ U) : z' i = z i := by
    by_cases hb : i ∈ B
    · simp [z',hb]
    · have hc : i ∈ C := by simpa [U,hb] using hi
      simpa [z',hb] using hyz i hc
  have hz' : z' ∈ hide U S := ⟨z,hz,he⟩
  have hyz' : Agree Bᶜ y z' := fun i hi => by simp [z',show i ∉ B from hi]
  obtain ⟨t,⟨w,hw,ht⟩,htz,htx⟩ :=
    L.indicator_rectangular ρ hr (L.projection ρ hp h U) B x (emb hx) y (emb hy)
      z' hz' hxy hyz'
  refine ⟨w,hw,?_,?_⟩
  · intro i hi
    have hn : i ∉ U := by simp [U,hi]
    exact (ht i hn).symm.trans ((htz i hi).trans (he i hn))
  · intro i hi
    have hn : i ∉ U := by simp [U,hi]
    refine (ht i hn).symm.trans ?_
    by_cases hb : i ∈ B
    · exact (htz i hb).trans ((he i hn).trans ((hxy i hb).trans (hyz i hi)).symm)
    · exact htx i hb

end Tables

section Simultaneous

variable [Fintype σ]

/-- Positions of the table of all ternary operations on the sorts. -/
abbrev OpIndex (D : σ → Type) := (t : σ) × D t × D t × D t

def opSort (D : σ → Type) : OpIndex D → σ := Sigma.fst

abbrev Operations (D : σ → Type) := Tuple D (opSort D)

def reindex (m : Malcev D) (s : I → σ) : Malcev (D ∘ s) where
  op i := m.op (s i)
  left i := m.left (s i)
  right i := m.right (s i)

def evalTriple {s : I → σ} (t : Operations D) (x y z : Tuple D s) : Tuple D s :=
  fun i => t ⟨s i,x i,y i,z i⟩

def preserves {s : I → σ} (S : Set (Tuple D s)) : Set (Operations D) :=
  {t | ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, evalTriple t x y z ∈ S}

variable (L : Tables A D) (ρ : A →+* K)

theorem Tables.operations [Fintype I] {s : I → σ} {S : Set (Tuple D s)}
    (h : L.Realizes ρ s S) : L.Realizes ρ (opSort D) (preserves S) := by
  let : ∀ i, Fintype ((D ∘ s) i) := fun i => inferInstanceAs (Fintype (D (s i)))
  let : Fintype (Tuple D s) := by unfold Tuple Row; infer_instance
  let Q := ↥S × ↥S × ↥S
  let : Fintype Q := by unfold Q; infer_instance
  let R : Q → Set (Operations D) :=
    fun q => {t | evalTriple t q.1.val q.2.1.val q.2.2.val ∈ S}
  have he : preserves S = {t | ∀ q, t ∈ R q} := by
    ext t
    exact ⟨fun ht q => ht _ q.1.property _ q.2.1.property _ q.2.2.property,
      fun ht x hx y hy z hz => ht (⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩)⟩
  rw [he]
  apply L.conjunction ρ
  intro q
  let k : I → OpIndex D := fun i => ⟨s i,q.1.val i,q.2.1.val i,q.2.2.val i⟩
  exact L.pullback ρ (opSort D) k S h

/-- The three coordinate projections satisfy every preservation constraint.
Rectangularity produces one common operation satisfying both identities. -/
theorem simultaneous [Fintype K] {p : ℕ} [CharP K p]
    (hp : ∀ t, Fintype.card (D t) < p) (hr : L.RectangularTables)
    {Λ : Type} [Fintype Λ] (I : Λ → Type) [∀ t, Fintype (I t)]
    (s : (t : Λ) → I t → σ) (R : (t : Λ) → Set (Tuple D (s t)))
    (h : ∀ t, L.Realizes ρ (s t) (R t)) :
    ∃ m : Malcev D, ∀ t, Stable (reindex m (s t)) (R t) := by
  let S := {w | ∀ t, w ∈ preserves (R t)}
  have hs : L.Realizes ρ (opSort D) S :=
    L.conjunction ρ (fun t => preserves (R t)) (fun t => L.operations ρ (h t))
  let x : Operations D := fun i => i.2.1
  let y : Operations D := fun i => i.2.2.1
  let z : Operations D := fun i => i.2.2.2
  have hx : x ∈ S := fun _ _ h _ _ _ _ => h
  have hy : y ∈ S := fun _ _ _ _ h _ _ => h
  have hz : z ∈ S := fun _ _ _ _ _ _ h => h
  let B : Set (OpIndex D) := {i | x i = y i}
  let C : Set (OpIndex D) := {i | y i = z i}
  obtain ⟨w,hw,hb,hc⟩ := L.projected_rectangle ρ hp hr hs B C hx hy hz
    (fun _ hi => hi) (fun _ hi => hi)
  let m : Malcev D :=
    ⟨fun t a b c => w ⟨t,a,b,c⟩,fun t a b => hb ⟨t,a,a,b⟩ rfl,
      fun t a b => hc ⟨t,a,b,b⟩ rfl⟩
  exact ⟨m,fun t a b c ha hb hc => hw t a ha b hb c hc⟩

end Simultaneous

end Holant.ClassicalSum

