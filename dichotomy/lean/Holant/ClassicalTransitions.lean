import Holant.ClassicalSweep
import Mathlib.Data.Fintype.Pi

/-!
# Pinning without a support oracle

A certified transition representation consists of a seed and a list of
unary tables. To pin a value we search only two distinguished positions
at a time. Each search records the composite unary map, so a new pin
can reuse the resulting witnesses. No Mal'tsev operation is passed to
the search program.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

variable {ι : Type} {D : ι → Type} {C : Type}

/-- At most one entry is needed for each fork key. -/
abbrev Key (D : ι → Type) := (i : ι) × D i × D i

structure Certificate (D : ι → Type) where
  seed : Option (Row D)
  maps : List (Table D)

section Witness

variable [Fintype ι] (o : OrderOf ι)

structure Represents (c : Certificate D) (S : Set (Row D)) : Prop where
  sound : ∀ x, c.seed = some x → x ∈ S
  seeded : S.Nonempty → ∃ x, c.seed = some x
  valid : ∀ f ∈ c.maps, f ∈ admissible S S
  covers : Covers o S {f | f ∈ c.maps}

variable {S : Set (Row D)} {m : Malcev D}

/-- The representation exists with linearly many unary tables when the
sort sizes are bounded. This lemma is independent of how they are learned. -/
theorem short_certificate [∀ i, Fintype (D i)] {d : ℕ}
    (hd : ∀ i, Fintype.card (D i) ≤ d) (hs : Stable m S) :
    ∃ c : Certificate D, Represents o c S ∧ c.maps.length ≤ Fintype.card ι * (d*d) + 1 := by
  classical
  obtain ⟨G,_,hc,hg,_,hb,_⟩ :=
    small_preparation o (Fintype.equivFin (Sigma D)) hs hd (Set.Subset.refl S)
  have seed : ∃ v : Option (Row D), (∀ x, v = some x → x ∈ S) ∧
      (S.Nonempty → ∃ x, v = some x) := by
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      exact ⟨some x, fun y h => (Option.some.inj h) ▸ hx, fun _ => ⟨x,rfl⟩⟩
    · exact ⟨none,fun _ h => by contradiction,fun h => False.elim (hn h)⟩
  obtain ⟨x,hx,he⟩ := seed
  refine ⟨⟨x,G.toList⟩,⟨hx,he,fun _ hf => hg (Finset.mem_toList.mp hf),?_⟩,?_⟩
  · intro i a b h
    obtain ⟨f,hf,hm⟩ := hc i a b h
    exact ⟨f,Finset.mem_toList.mpr hf,hm⟩
  · simpa using hb

def FixedBefore (o : OrderOf ι) (r : ℕ) (f : Table D) : Prop :=
  ∀ i, (o i).val < r → ∀ x, f ⟨i,x⟩ = x

variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

instance fixedDecidable (r : ℕ) (f : Table D) : Decidable (FixedBefore o r f) := by
  unfold FixedBefore
  infer_instance

variable (c : Certificate D) (u : Row D) (r : ℕ) [DecidableEq C] (color : Row D → C)

def extensions (k : ℕ) (g : Table D) : List (Table D) :=
  (c.maps.filter fun f => decide (FixedBefore o k f)).map (fun f => compose f g)

/-- Extend by certified maps at the next allowed position. Storing
compositions instead of words keeps every map the size of one table. -/
def words : ℕ → List (Table D)
  | 0 => [identity D]
  | k + 1 =>
    if r ≤ k then
      retain (fun f => color (act f u)) ((words k).flatMap (extensions o c k))
    else [identity D]

theorem words_start : words o c u r color r = [identity D] := by
  cases r <;> simp [words]

theorem words_valid (hc : Represents o c S) (k : ℕ) {f : Table D}
    (hf : f ∈ words o c u r color k) : f ∈ admissible S S ∧ FixedBefore o r f := by
  have idok : identity D ∈ admissible S S ∧ FixedBefore o r (identity D) :=
    ⟨fun _ hx => hx,fun _ _ _ => rfl⟩
  induction k generalizing f with
  | zero =>
    have h : f = identity D := by simpa [words] using hf
    exact h.symm ▸ idok
  | succ k ih =>
    rw [words] at hf
    split at hf
    · next hr =>
      obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp (retain_subset _ hf)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨hm,he⟩ := List.mem_filter.mp ha
      have hfix : FixedBefore o k a := of_decide_eq_true he
      obtain ⟨had,hgf⟩ := ih hg
      refine ⟨fun _ hx => hc.valid a hm _ (had _ hx),?_⟩
      intro i hi t
      exact (hfix i (hi.trans_le hr) _).trans (hgf i hi t)
    · have h : f = identity D := by simpa using hf
      exact h.symm ▸ idok

def reached (k : ℕ) : Set (Row D) :=
  {x | ∃ f ∈ words o c u r color k, act f u = x}

/-- The sweep returns a map with every attainable color above a fixed prefix. -/
theorem words_cover (hc : Represents o c S) (hu : u ∈ S) (hr : r ≤ Fintype.card ι)
    (hex : ClassExchange o S color) {v : Row D} (hv : v ∈ S) (hp : Prefix o r u v) :
    ∃ f ∈ words o c u r color (Fintype.card ι), color (act f u) = color v := by
  have hs (k : ℕ) : reached o c u r color k ⊆ S := by
    rintro x ⟨f,hf,rfl⟩
    exact (words_valid o c u r color hc k hf).1 _ hu
  have h0 : u ∈ reached o c u r color r :=
    ⟨identity D,by rw [words_start]; exact List.mem_singleton_self _,rfl⟩
  have step : ∀ i, r ≤ (o i).val → ∀ x ∈ reached o c u r color (o i).val, ∀ y ∈ S,
      Prefix o (o i).val x y →
      ∃ a ∈ S, Prefix o ((o i).val + 1) a y ∧
        ∃ b ∈ reached o c u r color ((o i).val + 1), color a = color b := by
    rintro i hi _ ⟨g,hg,rfl⟩ y hy hpre
    have hx := (words_valid o c u r color hc _ hg).1 _ hu
    obtain ⟨f,hf,hm,ht⟩ := hc.covers i (act g u i) (y i) ⟨_,hx,_,hy,hpre,rfl,rfl⟩
    have he : compose f g ∈ (words o c u r color (o i).val).flatMap
        (extensions o c (o i).val) := by
      exact List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr
        ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true hm⟩,rfl⟩⟩
    obtain ⟨t,ht',hc'⟩ := retain_color (fun w => color (act w u)) he
    refine ⟨act f (act g u),hc.valid _ hf _ hx,?_,act t u,⟨t,?_,rfl⟩,hc'⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
      · exact (hm j h _).trans (hpre j h)
      · have hji := o.injective (Fin.ext h)
        subst j
        exact ht
    · rw [words,ite_eq_left hi]
      exact ht'
  obtain ⟨_,⟨f,hf,rfl⟩,he⟩ := representative_sweep hex _ hs step h0 hv hp hr
  exact ⟨f,hf,he⟩

theorem words_nodup (k : ℕ) :
    ((words o c u r color k).map (fun f => color (act f u))).Nodup := by
  cases k with
  | zero => simp [words]
  | succ k =>
    rw [words]
    split
    · exact retain_nodup _ _
    · simp

theorem width_bound [Fintype C] (k : ℕ) :
    (words o c u r color k).length ≤ Fintype.card C := by
  let L := (words o c u r color k).map (fun f => color (act f u))
  have h : L.Nodup := words_nodup o c u r color k
  have he := List.toFinset_card_of_nodup h
  exact (show (words o c u r color k).length = L.toFinset.card from
    (List.length_map ..).symm.trans he.symm).le.trans (Finset.card_le_univ _)

end Witness

section OnePin

variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (o : OrderOf ι) (c : Certificate D) {S : Set (Row D)} {m : Malcev D}

def pairColor (l i : ι) (x : Row D) := (x l, x i)

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem pair_exchange (hs : Stable m S) (l i : ι) : ClassExchange o S (pairColor l i) := by
  intro k a ha b hb d hd he hp
  obtain ⟨hl,hi⟩ := Prod.mk.inj he
  refine ⟨mix m b a d,hs hb ha hd,?_,?_⟩
  · intro j hj
    unfold mix
    rw [hp j hj, m.right]
  · unfold pairColor mix
    rw [hl,hi,m.left,m.left]

/-- Find a composed transition reaching two prescribed values. -/
def seek (u : Row D) (r : ℕ) (l i : ι) (s : D l) (a : D i) :=
  (words o c u r (pairColor l i) (Fintype.card ι)).find?
    fun f => decide (pairColor l i (act f u) = (s,a))

variable {u : Row D} {l i : ι} {s : D l} {a b : D i} {r : ℕ} {f : Table D}

theorem seek_sound (hc : Represents o c S) (he : seek o c u r l i s a = some f) :
    f ∈ admissible S S ∧ FixedBefore o r f ∧ act f u l = s ∧ act f u i = a := by
  unfold seek at he
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  obtain ⟨hv,hf⟩ := words_valid o c u r (pairColor l i) hc _ hm
  exact ⟨hv,hf,Prod.mk.inj (of_decide_eq_true hp)⟩

theorem seek_complete (hc : Represents o c S) (hs : Stable m S)
    (hu : u ∈ S) (hr : r ≤ Fintype.card ι) {v : Row D} (hv : v ∈ S)
    (hp : Prefix o r u v) (hl : v l = s) (hi : v i = a) :
    ∃ f, seek o c u r l i s a = some f := by
  obtain ⟨g,hg,he⟩ := words_cover o c u r (pairColor l i) hc hu hr
    (pair_exchange o hs l i) hv hp
  have hit : pairColor l i (act g u) = (s,a) := he.trans (Prod.ext hl hi)
  cases h : seek o c u r l i s a with
  | some f => exact ⟨f,rfl⟩
  | none =>
    unfold seek at h
    exact False.elim (List.find?_eq_none.mp h g hg (decide_eq_true hit))

def fixValue (S : Set (Row D)) (l : ι) (s : D l) := {x ∈ S | x l = s}

omit [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem stable_fixValue (hs : Stable m S) (l : ι) (s : D l) :
    Stable m (fixValue S l s) := by
  rintro x y z ⟨hx,ex⟩ ⟨hy,ey⟩ ⟨hz,ez⟩
  exact ⟨hs hx hy hz, by unfold mix; rw [ex,ey,ez,m.left]⟩

/-- First reach (s,a), then change a to b while fixing the prefix.
Only the second map is needed for the next certificate. -/
def propose (l : ι) (s : D l) (k : Key D) : Option (Table D) :=
  c.seed.bind fun x =>
  (seek o c x 0 l k.1 s k.2.1).bind fun g =>
    seek o c (act g x) (o k.1).val l k.1 s k.2.2

theorem propose_sound (hc : Represents o c S)
    (he : propose o c l s ⟨i,a,b⟩ = some f) :
    f ∈ admissible (fixValue S l s) (fixValue S l s) ∧ Moves o f i a b := by
  obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨g,hg,hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,hl,hi⟩ := seek_sound o c hc hg
  obtain ⟨had,hfixed,hl',hi'⟩ := seek_sound o c hc hf
  change f ⟨l,act g x l⟩ = s at hl'
  change f ⟨i,act g x i⟩ = b at hi'
  rw [hl] at hl'
  rw [hi] at hi'
  refine ⟨?_,hfixed,hi'⟩
  rintro y ⟨hy,hys⟩
  exact ⟨had y hy, by unfold act; rw [hys,hl']⟩

theorem propose_complete (hc : Represents o c S) (hs : Stable m S)
    (hk : Fork o (fixValue S l s) i a b) : ∃ f, propose o c l s ⟨i,a,b⟩ = some f := by
  obtain ⟨v,⟨hv,hvs⟩,w,⟨hw,hws⟩,hp,hva,hwb⟩ := hk
  obtain ⟨x,hx⟩ := hc.seeded ⟨v,hv⟩
  have hxS := hc.sound x hx
  obtain ⟨g,hg⟩ := seek_complete o c hc hs hxS (Nat.zero_le _) hv
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) hvs hva
  obtain ⟨had,_,hgs,hga⟩ := seek_sound o c hc hg
  let y := mix m w v (act g x)
  have hy : y ∈ S := hs hw hv (had _ hxS)
  have hpy : Prefix o (o i).val (act g x) y := by
    intro j hj
    unfold y mix
    rw [hp j hj, m.left]
  have hyl : y l = s := by unfold y mix; rw [hws,hvs,m.left,hgs]
  have hyi : y i = b := by unfold y mix; rw [hva,hga,m.right,hwb]
  obtain ⟨f,hf⟩ := seek_complete o c hc hs (had _ hxS) (o i).isLt.le hy hpy hyl hyi
  exact ⟨f,Option.bind_eq_some_iff.mpr ⟨x,hx,Option.bind_eq_some_iff.mpr ⟨g,hg,hf⟩⟩⟩

/-- The list of all fork keys is linear in the arity for bounded sorts. -/
def pinOne (keys : List (Key D)) (l : ι) (s : D l) : Certificate D where
  seed := c.seed.bind fun x => (seek o c x 0 l l s s).map (fun f => act f x)
  maps := keys.filterMap (propose o c l s)

theorem pinOne_correct (keys : List (Key D)) (hk : ∀ k, k ∈ keys)
    (hc : Represents o c S) (hs : Stable m S) (l : ι) (s : D l) :
    Represents o (pinOne o c keys l s) (fixValue S l s) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨had,_,hl,_⟩ := seek_sound o c hc hf
    exact ⟨had _ (hc.sound x hx),hl⟩
  · rintro ⟨v,hv,hvl⟩
    obtain ⟨x,hx⟩ := hc.seeded ⟨v,hv⟩
    obtain ⟨f,hf⟩ := seek_complete o c hc hs (hc.sound _ hx) (Nat.zero_le _) hv
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) hvl hvl
    exact ⟨act f x,Option.bind_eq_some_iff.mpr
      ⟨x,hx,Option.map_eq_some_iff.mpr ⟨f,hf,rfl⟩⟩⟩
  · intro f hf
    obtain ⟨⟨i,a,b⟩,_,he⟩ := List.mem_filterMap.mp hf
    exact (propose_sound o c hc he).1
  · intro i a b h
    obtain ⟨f,hf⟩ := propose_complete o c hc hs h
    exact ⟨f,List.mem_filterMap.mpr ⟨_,hk _,hf⟩,(propose_sound o c hc hf).2⟩

end OnePin

section ManyPins

variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (o : OrderOf ι) (c : Certificate D) (keys : List (Key D)) {S : Set (Row D)}
  {m : Malcev D}

def pinMany (p : Pins D) : List ι → Certificate D
  | [] => c
  | i :: is =>
    let prev := pinMany p is
    match p i with
    | none => prev
    | some a => pinOne o prev keys i a

def partialPins (p : Pins D) (is : List ι) (S : Set (Row D)) : Set (Row D) :=
  {x ∈ S | ∀ i ∈ is, p i = none ∨ p i = some (x i)}

theorem pinMany_correct (hk : ∀ k, k ∈ keys) (hc : Represents o c S)
    (hs : Stable m S) (p : Pins D) (is : List ι) :
    Represents o (pinMany o c keys p is) (partialPins p is S) ∧
    Stable m (partialPins p is S) := by
  induction is with
  | nil =>
    have he : partialPins p [] S = S := by ext; simp [partialPins]
    rw [he,pinMany]
    exact ⟨hc,hs⟩
  | cons i is ih =>
    rw [pinMany]
    cases e : p i with
    | none =>
      have he : partialPins p (i :: is) S = partialPins p is S := by
        ext
        simp [partialPins,e]
      rw [he]
      exact ih
    | some a =>
      have he : partialPins p (i :: is) S = fixValue (partialPins p is S) i a := by
        ext x
        constructor
        · rintro ⟨hx,h⟩
          exact ⟨⟨hx,fun j hj => h j (List.mem_cons_of_mem i hj)⟩,
            by symm; simpa [e] using h i (List.mem_cons_self ..)⟩
        · rintro ⟨⟨hx,h⟩,ha⟩
          refine ⟨hx,?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact Or.inr (by rw [ha]; exact e)
          · exact h j hj
      rw [he]
      exact ⟨pinOne_correct o _ keys hk ih.1 ih.2 i a,stable_fixValue ih.2 i a⟩

def search (is : List ι) : Search D := fun p => (pinMany o c keys p is).seed

theorem search_correct (is : List ι) (hI : ∀ i, i ∈ is) (hk : ∀ k, k ∈ keys)
    (hc : Represents o c S) (hs : Stable m S) : Searches S (search o c keys is) := by
  have he (p : Pins D) : partialPins p is S = restrictTo S p := by
    ext x
    exact ⟨fun h => ⟨h.1,fun i => h.2 i (hI i)⟩,fun h => ⟨h.1,fun i _ => h.2 i⟩⟩
  have h (p) := (pinMany_correct o c keys hk hc hs p is).1
  constructor
  · intro p x hx
    rw [← he]
    exact (h p).sound x hx
  · intro p x hx
    rw [← he] at hx
    exact (h p).seeded ⟨x,hx⟩

/-- Width bound for the tables retained throughout a pinning. -/
theorem pinMany_size (p : Pins D) (is : List ι) :
    (pinMany o c keys p is).maps.length ≤ max c.maps.length keys.length := by
  induction is with
  | nil => exact le_max_left _ _
  | cons i is ih =>
    rw [pinMany]
    cases p i with
    | none => exact ih
    | some s => exact (List.length_filterMap_le _ _).trans (le_max_right _ _)

/-- Count each inspection of one candidate table in one expansion batch.
The search for a target pair uses only these batches and the final scan. -/
def trials (u : Row D) (r : ℕ) (l i : ι) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card ι),
    (words o c u r (pairColor l i) k).length * c.maps.length

theorem trials_bound {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    (u : Row D) (r : ℕ) (l i : ι) :
    trials o c u r l i ≤ Fintype.card ι * (d*d*c.maps.length) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (Fintype.card ι), d*d*c.maps.length := by
      apply Finset.sum_le_sum
      intro k _
      apply Nat.mul_le_mul_right
      have h := width_bound o c u r (pairColor l i) k
      rw [Fintype.card_prod] at h
      exact h.trans (Nat.mul_le_mul (hd l) (hd i))
    _ = _ := by simp

/-- An individual fork proposal costs at most two searches. -/
def proposalTrials (l : ι) (s : D l) (k : Key D) :=
  match c.seed with
  | none => 0
  | some x =>
    trials o c x 0 l k.1 +
      match seek o c x 0 l k.1 s k.2.1 with
      | none => 0
      | some f => trials o c (act f x) (o k.1).val l k.1

def pinTrials (l : ι) (s : D l) :=
  (match c.seed with
   | none => 0
   | some x => trials o c x 0 l l) +
    (keys.map (proposalTrials o c l s)).sum

private theorem sum_map_bound {A : Type} (f : A → ℕ) (L : List A) (b : ℕ)
    (h : ∀ x, f x ≤ b) : (L.map f).sum ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

theorem pinTrials_bound {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    (l : ι) (s : D l) :
    pinTrials o c keys l s ≤ (1 + keys.length * 2) * (Fintype.card ι * (d*d*c.maps.length)) := by
  unfold pinTrials
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc keys.length]
  apply Nat.add_le_add
  · cases c.seed with
    | none => exact Nat.zero_le _
    | some x => exact trials_bound o c hd x 0 l l
  · apply sum_map_bound
    intro k
    unfold proposalTrials
    cases c.seed with
    | none => exact Nat.zero_le _
    | some x =>
      rw [Nat.two_mul]
      apply Nat.add_le_add (trials_bound o c hd x 0 l k.1)
      cases seek o c x 0 l k.1 s k.2.1 with
      | none => exact Nat.zero_le _
      | some f => exact trials_bound o c hd (act f x) (o k.1).val l k.1

def allTrials (p : Pins D) : List ι → ℕ
  | [] => 0
  | i :: is => allTrials p is +
    match p i with
    | none => 0
    | some a => pinTrials o (pinMany o c keys p is) keys i a

theorem allTrials_bound {d : ℕ} (hd : ∀ i, Fintype.card (D i) ≤ d)
    (p : Pins D) (is : List ι) :
    allTrials o c keys p is ≤ is.length *
      ((1 + keys.length * 2) * (Fintype.card ι * (d*d*max c.maps.length keys.length))) := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [allTrials,List.length_cons,Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add ih
    cases p i with
    | none => exact Nat.zero_le _
    | some a =>
      exact (pinTrials_bound o _ keys hd i a).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (pinMany_size o c keys p is))))

end ManyPins

end Holant.ClassicalSum

