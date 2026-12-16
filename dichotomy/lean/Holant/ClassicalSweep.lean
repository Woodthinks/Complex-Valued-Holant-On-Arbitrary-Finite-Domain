import Holant.Transitions
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-!
# Computing representative rows with pinning queries

Cai and Chen's type sweep, as used in Section 6 of the dichotomy paper.
An oracle supplies a row extending a partial assignment. The program keeps
one row for each color it encounters. Neither a Mal'tsev operation nor
any enumeration of the full relation is an input to the program.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

variable {ι : Type} {D : ι → Type} {C X : Type}

abbrev Pins (D : ι → Type) := (i : ι) → Option (D i)
abbrev Search (D : ι → Type) := Pins D → Option (Row D)

def Meets (p : Pins D) (x : Row D) : Prop :=
  ∀ i, p i = none ∨ p i = some (x i)

def restrictTo (S : Set (Row D)) (p : Pins D) := {x ∈ S | Meets p x}

/-- The two specifications of a completion query. -/
structure Searches (S : Set (Row D)) (Q : Search D) : Prop where
  sound : ∀ p x, Q p = some x → x ∈ restrictTo S p
  complete : ∀ p x, x ∈ restrictTo S p → ∃ y, Q p = some y

section Pins

variable {m : Malcev D} {S : Set (Row D)} {Q : Search D}

theorem meets_mix {p : Pins D} {x y z : Row D}
    (hx : Meets p x) (hy : Meets p y) (hz : Meets p z) : Meets p (mix m x y z) := by
  intro i
  by_cases hi : p i = none
  · exact Or.inl hi
  have he := (hx i).resolve_left hi
  have hf := (hy i).resolve_left hi
  have hg := (hz i).resolve_left hi
  right
  unfold mix
  rw [Option.some.inj (he.symm.trans hf), m.left]
  exact hg

theorem stable_restrict (h : Stable m S) (p : Pins D) :
    Stable m (restrictTo S p) :=
  fun _ _ _ hx hy hz => ⟨h hx.1 hy.1 hz.1, meets_mix hx.2 hy.2 hz.2⟩

def combine (p q : Pins D) : Pins D := fun i => (p i).or (q i)

theorem meets_combine {p q : Pins D} {x : Row D} (hp : Meets p x) (hq : Meets q x) :
    Meets (combine p q) x := by
  intro i
  rcases hp i with h|h
  · simpa only [combine, h, Option.none_or] using hq i
  · right
    rw [combine, h]
    rfl

theorem meets_first {p q : Pins D} {x : Row D} (h : Meets (combine p q) x) :
    Meets p x := by
  intro i
  have hh := h i
  cases hi : p i with
  | none => exact Or.inl rfl
  | some a => simpa [combine,hi] using hh

theorem meets_second {p q : Pins D} {x y : Row D}
    (hp : Meets p x) (hq : Meets q x) (h : Meets (combine p q) y) : Meets q y := by
  intro i
  rcases hp i with hi|hi
  · simpa [combine,hi] using h i
  · have he : x i = y i := by simpa [combine,hi] using h i
    rw [← he]
    exact hq i

variable [Fintype ι] [∀ i, DecidableEq (D i)]

instance meetsDecidable (p : Pins D) (x : Row D) : Decidable (Meets p x) := by
  unfold Meets
  infer_instance

/-- Merge the two pin sets. A conflicting prescription is detected on
the returned row. This construction makes one underlying query. -/
def restricted (Q : Search D) (p : Pins D) : Search D := fun q =>
  (Q (combine p q)).filter fun x => decide (Meets q x)

theorem Searches.restricted (h : Searches S Q) (p : Pins D) :
    Searches (restrictTo S p) (ClassicalSum.restricted Q p) := by
  constructor
  · intro q y hy
    obtain ⟨he,hq⟩ := Option.filter_eq_some_iff.mp hy
    obtain ⟨hs,hp⟩ := h.sound _ _ he
    exact ⟨⟨hs,meets_first hp⟩, of_decide_eq_true hq⟩
  · rintro q x ⟨⟨hs,hp⟩,hq⟩
    obtain ⟨y,he⟩ := h.complete (combine p q) x ⟨hs,meets_combine hp hq⟩
    have hqy := meets_second hp hq (h.sound _ _ he).2
    exact ⟨y, Option.filter_eq_some_iff.mpr ⟨he,decide_eq_true hqy⟩⟩

end Pins

section Retention

variable [DecidableEq C] (color : X → C)

/-- Keep the last occurrence of each color, using only equality tests. -/
def retain : List X → List X
  | [] => []
  | a :: xs =>
    let ys := retain xs
    if color a ∈ ys.map color then ys else a :: ys

theorem retain_subset {xs : List X} {x : X} (h : x ∈ retain color xs) : x ∈ xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    simp only [retain] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)

theorem retain_color {xs : List X} {x : X} (h : x ∈ xs) :
    ∃ y ∈ retain color xs, color x = color y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [retain]
    rcases List.mem_cons.mp h with h|h
    · subst x
      split
      · next hx =>
        obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
        exact ⟨y,hy,he.symm⟩
      · exact ⟨a,List.mem_cons_self ..,rfl⟩
    · obtain ⟨y,hy,he⟩ := ih h
      split
      · exact ⟨y,hy,he⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

theorem retain_nodup (xs : List X) : ((retain color xs).map color).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [retain]
    split
    · exact ih
    · next hn => exact List.nodup_cons.mpr ⟨hn,ih⟩

end Retention

section Sweep

variable [Fintype ι] [DecidableEq C]

/-- Prescribe the already fixed prefix and one new letter. -/
def extend (o : OrderOf ι) (i : ι) (x : Row D) (a : D i) : Pins D :=
  fun j => if (o j).val < (o i).val then some (x j)
    else if h : o j = o i then some ((o.injective h).symm ▸ a) else none

theorem meets_extend (o : OrderOf ι) (i : ι) {u v : Row D}
    (h : Prefix o (o i).val u v) : Meets (extend o i u (v i)) v := by
  intro j
  by_cases hj : (o j).val < (o i).val
  · simp [extend,hj,h j hj]
  by_cases he : o j = o i
  · have e := o.injective he
    subst j
    simp [extend]
  · simp [extend,hj,he]

theorem prefix_extend (o : OrderOf ι) (i : ι) {u v y : Row D}
    (h : Prefix o (o i).val u v) (hy : Meets (extend o i u (v i)) y) :
    Prefix o ((o i).val + 1) y v := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht|he
  · have heq : u j = y j := by simpa [extend,ht] using hy j
    exact heq.symm.trans (h j ht)
  · have e := o.injective (Fin.ext he)
    subst j
    symm
    simpa [extend] using hy i

variable (o : OrderOf ι) (letters : (i : ι) → List (D i))
  (Q : Search D) (color : Row D → C)

/-- Each element is a query to the completion oracle. -/
def plan (i : ι) (xs : List (Row D)) : List (Pins D) :=
  xs.flatMap fun u => (letters i).map (extend o i u)

def level : ℕ → List (Row D)
  | 0 => (Q fun _ => none).toList
  | k + 1 =>
    if h : k < Fintype.card ι then
      retain color ((plan o letters (o.symm ⟨k,h⟩) (level k)).filterMap Q)
    else []

theorem level_next (i : ι) :
    level o letters Q color ((o i).val + 1) =
      retain color ((plan o letters i (level o letters Q color (o i).val)).filterMap Q) := by
  simp [level]

def sweep := level o letters Q color (Fintype.card ι)

/-- The palette is needed only to bound the number of queries. -/
def FewColors (S : Set (Row D)) (color : Row D → C) (b : ℕ) : Prop :=
  ∃ palette : Finset C, palette.card ≤ b ∧ ∀ x ∈ S, color x ∈ palette

variable {Q} {S : Set (Row D)} {b d : ℕ}

theorem level_sound (hQ : Searches S Q) (k : ℕ) {x : Row D}
    (hx : x ∈ level o letters Q color k) : x ∈ S := by
  cases k with
  | zero => exact (hQ.sound _ _ (Option.mem_toList.mp hx)).1
  | succ k =>
    rw [level] at hx
    split at hx
    · obtain ⟨q,_,hq⟩ := List.mem_filterMap.mp (retain_subset color hx)
      exact (hQ.sound q x hq).1
    · contradiction

theorem level_nodup (k : ℕ) :
    ((level o letters Q color k).map color).Nodup := by
  cases k with
  | zero =>
    rw [level]
    cases Q (fun _ => none) <;> simp
  | succ k =>
    rw [level]
    split
    · exact retain_nodup _ _
    · simp

theorem level_length (hQ : Searches S Q) (hC : FewColors S color b) (k : ℕ) :
    (level o letters Q color k).length ≤ b := by
  obtain ⟨P,hP,hmem⟩ := hC
  calc
    _ = ((level o letters Q color k).map color).toFinset.card := by
      rw [List.toFinset_card_of_nodup (level_nodup o letters color k), List.length_map]
    _ ≤ P.card := by
      apply Finset.card_le_card
      intro c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      exact hmem x (level_sound o letters color hQ k hx)
    _ ≤ _ := hP

theorem level_extend (hQ : Searches S Q) (hL : ∀ i a, a ∈ letters i)
    (i : ι) (u : Row D) (hu : u ∈ level o letters Q color (o i).val)
    (v : Row D) (hv : v ∈ S) (h : Prefix o (o i).val u v) :
    ∃ a ∈ S, Prefix o ((o i).val + 1) a v ∧
      ∃ b ∈ level o letters Q color ((o i).val+1), color a = color b := by
  obtain ⟨a,ha⟩ := hQ.complete _ v ⟨hv,meets_extend o i h⟩
  have hs := hQ.sound _ a ha
  refine ⟨a,hs.1,prefix_extend o i h hs.2,?_⟩
  rw [level_next]
  apply retain_color
  apply List.mem_filterMap.mpr
  refine ⟨_,?_,ha⟩
  exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v i,hL _ _,rfl⟩⟩

theorem sweep_covers (hQ : Searches S Q) (hL : ∀ i a, a ∈ letters i)
    (ex : ClassExchange o S color) (x : Row D) (hx : x ∈ S) :
    ∃ y ∈ sweep o letters Q color, color y = color x := by
  obtain ⟨u,hu⟩ := hQ.complete (fun _ => none) x ⟨hx, fun _ => Or.inl rfl⟩
  exact representative_sweep (r := 0) (x := u) ex
    (fun k => {v | v ∈ level o letters Q color k})
    (fun k _ => level_sound o letters color hQ k)
    (fun i _ => level_extend o letters color hQ hL i)
    (Option.mem_toList.mpr hu) hx (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (Nat.zero_le _)

/-- The root query and all the requests in the expansion batches. -/
def requests (Q : Search D) (color : Row D → C) :=
  1 + ∑ i, (plan o letters i (level o letters Q color (o i).val)).length

theorem plan_length (i : ι) (xs : List (Row D)) :
    (plan o letters i xs).length = xs.length * (letters i).length := by
  induction xs with
  | nil => simp [plan]
  | cons x xs ih =>
    unfold plan at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem requests_bound (hQ : Searches S Q) (hC : FewColors S color b)
    (hL : ∀ i, (letters i).length ≤ d) :
    requests o letters Q color ≤ 1 + Fintype.card ι * (b*d) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : ι, b*d := by
      apply Finset.sum_le_sum
      intro i _
      rw [plan_length]
      exact Nat.mul_le_mul (level_length o letters color hQ hC _) (hL i)
    _ = _ := by simp

end Sweep

section Filters

/-- Stability of the equality-of-directions relation on pairs of rows.
The same operation is used on both copies of each variable. -/
structure Congruence (m : Malcev D) (S : Set (Row D)) (color : Row D → C) : Prop where
  stable : Stable m S
  compatible : ∀ ⦃x y z u v w⦄, x ∈ S → y ∈ S → z ∈ S → u ∈ S → v ∈ S → w ∈ S →
    color x = color u → color y = color v → color z = color w →
      color (mix m x y z) = color (mix m u v w)

variable {m : Malcev D} {S : Set (Row D)} {color : Row D → C}

theorem Congruence.restrict (h : Congruence m S color) (p : Pins D) :
    Congruence m (restrictTo S p) color :=
  ⟨stable_restrict h.stable p,
    fun _ _ _ _ _ _ hx hy hz hu hv hw =>
      h.compatible hx.1 hy.1 hz.1 hu.1 hv.1 hw.1⟩

theorem Congruence.fiber (h : Congruence m S color) (c : C) :
    Stable m {x ∈ S | color x = c} := by
  rintro x y z ⟨hx,hxc⟩ ⟨hy,hyc⟩ ⟨hz,hzc⟩
  have he := h.compatible hx hy hz hz hz hz (hxc.trans hzc.symm) (hyc.trans hzc.symm) rfl
  have hid : mix m z z z = z := funext fun i => m.left i _ _
  exact ⟨h.stable hx hy hz, he.trans ((congrArg color hid).trans hzc)⟩

theorem Congruence.exchange [Fintype ι] (h : Congruence m S color) (o : OrderOf ι) :
    ClassExchange o S color := by
  intro k a ha b hb c hc hab hac
  refine ⟨mix m b a c, h.stable hb ha hc, ?_, ?_⟩
  · intro i hi
    unfold mix
    rw [hac i hi, m.right]
  · have he := h.compatible hb ha hc ha ha hc hab.symm rfl rfl
    exact he.trans (congrArg color (funext fun i => m.left i _ _))

variable [Fintype ι] [∀ i, DecidableEq (D i)] [DecidableEq C]
variable (o : OrderOf ι) (letters : (i : ι) → List (D i))

def select (Q : Search D) (color : Row D → C) (accept : Row D → Bool) : Search D :=
  fun p => (sweep o letters (restricted Q p) color).find? accept

/-- Pin any union of classes. A new pin constraint is merged with each
completion query, so the bound counts calls to the original oracle. -/
theorem select_correct {Q : Search D} (hQ : Searches S Q) (hL : ∀ i a, a ∈ letters i)
    (h : Congruence m S color) (accept : Row D → Bool)
    (hc : ∀ x ∈ S, ∀ y ∈ S, color x = color y → accept x = accept y) :
    Searches {x ∈ S | accept x = true} (select o letters Q color accept) := by
  constructor
  · intro p y hy
    unfold select at hy
    have hm := List.mem_of_find?_eq_some hy
    have ht := List.find?_some hy
    have hs := level_sound o letters color (hQ.restricted p) (Fintype.card ι) hm
    exact ⟨⟨hs.1,ht⟩,hs.2⟩
  · rintro p x ⟨⟨hx,haccept⟩,hp⟩
    obtain ⟨y,hy,he⟩ := sweep_covers o letters color (hQ.restricted p) hL
      ((h.restrict p).exchange o) x ⟨hx,hp⟩
    have hs := level_sound o letters color (hQ.restricted p) (Fintype.card ι) hy
    have hat : accept y = true := (hc y hs.1 x hx he).trans haccept
    unfold select
    cases hfind : List.find? accept (sweep o letters (restricted Q p) color) with
    | none => exact False.elim (List.find?_eq_none.mp hfind y hy hat)
    | some r => exact ⟨r,rfl⟩

theorem select_requests {Q : Search D} (hQ : Searches S Q) {b d : ℕ}
    (hC : FewColors S color b) (hL : ∀ i, (letters i).length ≤ d) (p : Pins D) :
    requests o letters (restricted Q p) color ≤ 1 + Fintype.card ι * (b*d) := by
  obtain ⟨P,hP,he⟩ := hC
  exact requests_bound o letters color (hQ.restricted p)
    ⟨P,hP,fun x hx => he x hx.1⟩ hL

end Filters

end Holant.ClassicalSum

