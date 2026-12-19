import Holant.ClassicalGuard

/-!
# Queries against a tentative family of maps

The pair-coordinate search either locates a failed sample test or returns
the required answer. It suffices for constructing all fork maps under one
additional pin. The recursive calls retain a failure locator, not a
promise of global validity.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι α β ε : Type} {D : ι → Type}

/-- Traverse a bounded key list, returning the first failure. -/
def batch (f : α → Except ε β) : List α → Except ε (List β)
  | [] => .ok []
  | a :: xs => (f a).bind fun b => (batch f xs).bind fun ys => .ok (b :: ys)

structure Batch (R : α → β → Prop) (xs : List α) (ys : List β) : Prop where
  sound : ∀ b ∈ ys, ∃ a ∈ xs, R a b
  complete : ∀ a ∈ xs, ∃ b ∈ ys, R a b
  length : ys.length = xs.length

theorem batch_correct {B : ε → Prop} {R : α → β → Prop} {f : α → Except ε β}
    {xs : List α} (h : ∀ a ∈ xs, Holds B (R a) (f a)) :
    Holds B (Batch R xs) (batch f xs) := by
  induction xs with
  | nil => exact ⟨by simp,by simp,rfl⟩
  | cons a xs ih =>
    rw [batch]
    apply (h a List.mem_cons_self).bind
    intro b hb
    apply (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))).bind
    intro ys hy
    constructor
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ⟨a,List.mem_cons_self,hb⟩
      obtain ⟨c,hc,he⟩ := hy.sound _ hd
      exact ⟨c,List.mem_cons_of_mem _ hc,he⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨b,List.mem_cons_self,hb⟩
      obtain ⟨d,hd,he⟩ := hy.complete _ hc
      exact ⟨d,List.mem_cons_of_mem _ hd,he⟩
    · rw [List.length_cons,List.length_cons,hy.length]

variable [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (o : OrderOf ι) (B : Row D → Prop) (S : Set (Row D)) (test : Row D → Bool) (c : Proposals D)
  (u : Row D) (r : ℕ) (l i : ι) (s : D l) (a : D i)

def locate : Except (Row D) (Option (Device D)) :=
  (sweep o u r (pairColor l i) test c (Fintype.card ι)).bind fun xs =>
    .ok (xs.find? (fun f => decide (pairColor l i (f.run u) = (s,a))))

structure Found (q : Option (Device D)) : Prop where
  sound : ∀ f, q = some f → Valid o B S u r f ∧ f.run u l = s ∧ f.run u i = a
  complete : ∀ y ∈ S, Prefix o r u y → y l = s → y i = a → ∃ f, q = some f

variable {o B S test c u r l i s a} {m : Malcev D}

theorem locate_correct (hc : Ready o B S c) (ht : Decides S test) (hs : Stable m S)
    (hu : u ∈ S) (r : ℕ) (l i : ι) (s : D l) (a : D i) :
    Holds B (Found o B S u r l i s a) (locate o test c u r l i s a) := by
  unfold locate
  apply (sweep_correct (r := r) hc ht (pair_exchange o hs l i) hu le_rfl).bind
  intro xs hx
  constructor
  · intro f hf
    have hz := List.find?_some hf
    exact ⟨hx.valid _ (List.mem_of_find?_eq_some hf),Prod.mk.inj (of_decide_eq_true hz)⟩
  · intro y hy hp hl hi
    obtain ⟨f,hf,he⟩ := hx.exact hy hp
    rw [show pairColor l i y = (s,a) from Prod.ext hl hi] at he
    cases h : xs.find? (fun g => decide (pairColor l i (g.run u) = (s,a))) with
    | some g => exact ⟨g,rfl⟩
    | none => exact (List.find?_eq_none.mp h _ hf (decide_eq_true he)).elim

def candidate (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)
    (l : ι) (s : D l) (k : Key D) : Except (Row D) (Option (Device D)) :=
  match c.seed with
  | none => .ok none
  | some x =>
    (locate o test c x 0 l k.1 s k.2.1).bind fun q =>
      match q with
      | none => .ok none
      | some g => locate o test c (g.run x) (o k.1).val l k.1 s k.2.2

structure Responds (o : OrderOf ι) (B : Row D → Prop) (S : Set (Row D))
    (k : Key D) (q : Option (Device D)) : Prop where
  safe : ∀ f, q = some f → Device.Safe B S f
  covers : Fork o S k.1 k.2.1 k.2.2 → ∃ f, q = some f ∧ Moves o f.table k.1 k.2.1 k.2.2

theorem candidate_correct (hc : Ready o B S c) (ht : Decides S test) (hs : Stable m S)
    (l : ι) (s : D l) (k : Key D) :
    Holds B (Responds o B (fixValue S l s) k) (candidate o test c l s k) := by
  obtain ⟨i,a,b⟩ := k
  unfold candidate
  cases hx : c.seed with
  | none =>
    refine ⟨by simp,?_⟩
    rintro ⟨v,hv,_⟩
    obtain ⟨_,he⟩ := hc.seeded ⟨v,hv.1⟩
    simp [hx] at he
  | some x =>
    apply (locate_correct hc ht hs (hc.sound _ hx) 0 l i s a).bind
    intro q hq
    cases q with
    | none =>
      refine ⟨by simp,?_⟩
      rintro ⟨v,⟨hv,hvl⟩,_,_,_,hvi,_⟩
      obtain ⟨_,he⟩ := hq.complete v hv (fun _ h => (Nat.not_lt_zero _ h).elim) hvl hvi
      contradiction
    | some g =>
      obtain ⟨hg,hgl,hgi⟩ := hq.sound g rfl
      apply (locate_correct hc ht hs hg.live (o i).val l i s b).mono
      intro p hp
      have prop (f : Device D) (he : p = some f) :
          Device.Safe B (fixValue S l s) f ∧ Moves o f.table i a b := by
        obtain ⟨hf,hfl,hfi⟩ := hp.sound _ he
        change f.table ⟨l,g.run x l⟩ = s at hfl
        change f.table ⟨i,g.run x i⟩ = b at hfi
        rw [hgl] at hfl
        rw [hgi] at hfi
        exact ⟨hf.safe.pin hfl,hf.fixed,hfi⟩
      refine ⟨fun f he => (prop f he).1,?_⟩
      rintro ⟨v,⟨hv,hvs⟩,w,⟨hw,hws⟩,hpre,hva,hwb⟩
      let y := mix m w v (g.run x)
      have hy : y ∈ S := hs hw hv hg.live
      have hpy : Prefix o (o i).val (g.run x) y := by
        intro j hj
        unfold y mix
        rw [hpre j hj,m.left]
      have hyl : y l = s := by unfold y mix; rw [hws,hvs,m.left,hgl]
      have hyi : y i = b := by unfold y mix; rw [hva,hgi,m.right,hwb]
      obtain ⟨f,hf⟩ := hp.complete y hy hpy hyl hyi
      exact ⟨f,hf,(prop f hf).2⟩

structure Seed (S : Set (Row D)) (q : Option (Row D)) : Prop where
  sound : ∀ x, q = some x → x ∈ S
  complete : S.Nonempty → ∃ x, q = some x

def nextSeed (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)
    (l : ι) (s : D l) : Except (Row D) (Option (Row D)) :=
  match c.seed with
  | none => .ok none
  | some x => (locate o test c x 0 l l s s).bind fun q => .ok (q.map fun f => f.run x)

theorem nextSeed_correct (hc : Ready o B S c) (ht : Decides S test) (hs : Stable m S)
    (l : ι) (s : D l) :
    Holds B (Seed (fixValue S l s)) (nextSeed o test c l s) := by
  unfold nextSeed
  cases hx : c.seed with
  | none =>
    refine ⟨by simp,?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨_,he⟩ := hc.seeded ⟨v,hv.1⟩
    simp [hx] at he
  | some x =>
    apply (locate_correct hc ht hs (hc.sound _ hx) 0 l l s s).bind
    intro q hq
    constructor
    · intro y hy
      obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨hv,hl,_⟩ := hq.sound f hf
      exact ⟨hv.live,hl⟩
    · rintro ⟨v,hv,hvl⟩
      obtain ⟨g,hg⟩ := hq.complete v hv (fun _ h => (Nat.not_lt_zero _ h).elim) hvl hvl
      exact ⟨g.run x,Option.map_eq_some_iff.mpr ⟨g,hg,rfl⟩⟩

def pinStep (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)
    (keys : List (Key D)) (l : ι) (s : D l) : Except (Row D) (Proposals D) :=
  (nextSeed o test c l s).bind fun q =>
    (batch (candidate o test c l s) keys).bind fun qs => .ok ⟨q,qs.filterMap id⟩

variable {keys : List (Key D)}

theorem pinStep_correct (hc : Ready o B S c) (ht : Decides S test) (hs : Stable m S)
    (hk : ∀ k, k ∈ keys) (l : ι) (s : D l) :
    Holds B (fun d => Ready o B (fixValue S l s) d ∧ d.devices.length ≤ keys.length)
      (pinStep o test c keys l s) := by
  unfold pinStep
  apply (nextSeed_correct hc ht hs l s).bind
  intro q hq
  apply (batch_correct (xs := keys) (fun k _ => candidate_correct hc ht hs l s k)).bind
  intro qs hqs
  refine ⟨⟨hq.sound,hq.complete,?_,?_⟩,(List.length_filterMap_le _ _).trans hqs.length.le⟩
  · intro f hf
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hf
    obtain ⟨k,_,hr⟩ := hqs.sound p hp
    exact hr.safe f he
  · intro i a b h
    obtain ⟨p,hp,hr⟩ := hqs.complete ⟨i,a,b⟩ (hk _)
    obtain ⟨f,hf,hm⟩ := hr.covers h
    exact ⟨f,List.mem_filterMap.mpr ⟨p,hp,hf⟩,hm⟩

def pinCheck (test : Row D → Bool) (p : Pins D) (is : List ι) (x : Row D) :=
  test x && is.all (fun i => decide (p i = none ∨ p i = some (x i)))

omit [Fintype ι] [∀ i, Fintype (D i)] in
theorem pinCheck_correct (ht : Decides S test) (p : Pins D) (is : List ι) :
    Decides (partialPins p is S) (pinCheck test p is) := by
  intro x
  simp only [pinCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,ht x,partialPins,
    Set.mem_ofPred_eq]

/-- On success the new seed is certified for the requested pins. -/
def pinAll (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)
    (keys : List (Key D)) (p : Pins D) : List ι → Except (Row D) (Proposals D)
  | [] => .ok c
  | i :: is =>
    (pinAll o test c keys p is).bind fun d =>
      match p i with
      | none => .ok d
      | some a => pinStep o (pinCheck test p is) d keys i a

theorem pinAll_correct (hc : Ready o B S c) (ht : Decides S test) (hs : Stable m S)
    (hk : ∀ k, k ∈ keys) (p : Pins D) (is : List ι) :
    Holds B (fun d => Ready o B (partialPins p is S) d ∧ Stable m (partialPins p is S) ∧
      d.devices.length ≤ max c.devices.length keys.length) (pinAll o test c keys p is) := by
  induction is with
  | nil =>
    have he : partialPins p [] S = S := by ext; simp [partialPins]
    rw [he,pinAll]
    exact ⟨hc,hs,le_max_left _ _⟩
  | cons i is ih =>
    rw [pinAll]
    apply ih.bind
    rintro d ⟨hd,hst,hlen⟩
    cases he : p i with
    | none =>
      have hp : partialPins p (i :: is) S = partialPins p is S := by
        ext
        simp [partialPins,he]
      rw [hp]
      exact ⟨hd,hst,hlen⟩
    | some a =>
      have hp : partialPins p (i :: is) S = fixValue (partialPins p is S) i a := by
        ext x
        simp only [partialPins,Set.mem_ofPred_eq,List.mem_cons,forall_eq_or_imp,he,
          Option.some_ne_none,false_or,Option.some.injEq,fixValue]
        exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1.symm⟩,fun h => ⟨h.1.1,h.2.symm,h.1.2⟩⟩
      rw [hp]
      apply (pinStep_correct hd (pinCheck_correct ht p is) hst hk i a).mono
      exact fun _ h => ⟨h.1,stable_fixValue hst i a,h.2.trans (le_max_right _ _)⟩

/-- A successful pinning query answers both feasibility and witness recovery. -/
def query (o : OrderOf ι) (test : Row D → Bool) (c : Proposals D)
    (keys : List (Key D)) (is : List ι) (p : Pins D) : Except (Row D) (Option (Row D)) :=
  (pinAll o test c keys p is).bind fun d => .ok d.seed

theorem query_correct (hc : Ready o B S c) (ht : Decides S test) (hs : Stable m S)
    (hk : ∀ k, k ∈ keys) (is : List ι) (hI : ∀ i, i ∈ is) (p : Pins D) :
    Holds B (Seed (restrictTo S p)) (query o test c keys is p) := by
  unfold query
  apply (pinAll_correct hc ht hs hk p is).bind
  rintro d ⟨hd,_⟩
  have he : restrictTo S p = partialPins p is S := by
    ext x
    exact ⟨fun h => ⟨h.1,fun i _ => h.2 i⟩,fun h => ⟨h.1,fun i => h.2 i (hI i)⟩⟩
  rw [he]
  exact ⟨hd.sound,hd.seeded⟩

end Learning

end Holant.ClassicalSum

