import Holant.ClassicalCandidates

/-!
# Preparing the tentative maps at one stage

A sampled relation has at most one learned map per fork key. Any
counterexample exposes a new row excluded by at least one map that passed
all old tests. This is the descent certificate used across equality stages.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε : Type} {D : ι → Type} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {B : ε → Prop} {S : Set (Row D)} {Q : Oracle ε D} {m : Malcev D}
  {d : ℕ} {lower : Solver}

def Failed (S : Set (Row D)) (X : List (Row D)) (x : Row D) :=
  x ∈ S ∧ ∃ f ∈ admissible {y | y ∈ X} S, act f x ∉ S

def sample (X : List (Row D)) (s : Row D) : Fin (X.length+1) → Row D :=
  Fin.cases s X.get

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem sample_mem {X : List (Row D)} {s : Row D} (hs : s ∈ S) (h : ∀ x ∈ X, x ∈ S)
    (k : Fin (X.length+1)) : sample X s k ∈ S := by
  cases k using Fin.cases with
  | zero => exact hs
  | succ k => exact h _ (List.get_mem X k)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem sample_safe {X : List (Row D)} {s : Row D} {f : Table D}
    (h : ∀ k, act f (sample X s k) ∈ S) :
    Device.Safe (Failed S X) S (Device.basic f) := by
  intro x hx hn
  refine ⟨hx,f,?_,hn⟩
  intro y hy
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (show y ∈ X from hy)
  exact h k.succ

def before (o : OrderOf ι) (i : ι) := Finset.univ.filter (fun j => (o j).val < (o i).val)

omit [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem before_iff (o : OrderOf ι) (i j : ι) :
    j ∈ before o i ↔ (o j).val < (o i).val := by simp [before]

def oneMap (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (X : List (Row D))
    (s : Row D) (k : Key D) : Except ε (Option (Device D)) :=
  (agreePair Q (before L.order k.1) k.1 k.2.1 k.2.2).bind fun q =>
    match q with
    | none => .ok none
    | some p =>
      (grow Q k.1 k.2.1 k.2.2 p L.indices).bind fun w =>
        (learn lower L Q (sample X s) w k.1 k.2.1 k.2.2).bind fun f => .ok (f.map Device.basic)

theorem oneMap_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (L : Catalog D)
    {X : List (Row D)} (hx : ∀ x ∈ X, x ∈ S) {s : Row D} (hs' : s ∈ S) (k : Key D) :
    Holds B (Responds L.order (Failed S X) S k) (oneMap lower L Q X s k) := by
  obtain ⟨i,a,b⟩ := k
  have hi : i ∉ before L.order i := fun hi => (Nat.lt_irrefl _) ((before_iff _ _ _).mp hi)
  unfold oneMap
  apply (agreePair_correct h hs hi a b).bind
  intro q hq
  cases q with
  | none =>
    refine ⟨by simp,?_⟩
    rintro ⟨u,hu,v,hv,hp,ha,hb⟩
    obtain ⟨_,he⟩ := hq.complete ⟨u,hu,v,hv,
      fun j hj => hp j ((before_iff L.order i j).mp hj),ha,hb⟩
    contradiction
  | some p =>
    obtain ⟨hp,hf⟩ := hq.valid p rfl
    apply (grow_correct h hs hf L.indices).bind
    intro w hw
    have hmax : MaxFork S i a b w :=
      ⟨hw.fits,fun j => hw.maximal j (L.complete j)⟩
    apply (learn_correct hl h hs hn hmax L (sample_mem hs' hx)).bind
    rintro _ ⟨f,rfl,hf',hid,he⟩
    constructor
    · intro g hg
      have hgf : Device.basic f = g := Option.some.inj hg
      subst g
      exact sample_safe hf'
    · intro _
      refine ⟨Device.basic f,rfl,?_,he⟩
      intro j hj c
      apply hid j
      apply hw.extendsSet
      rw [hp]
      exact (before_iff _ _ _).mpr hj

def train (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (X : List (Row D)) :
    Except ε (Proposals D) :=
  (Q.ask (emptyPins _)).bind fun q =>
    match q with
    | none => .ok ⟨none,[]⟩
    | some s =>
      (batch (oneMap lower L Q X s) L.keys).bind fun fs =>
        .ok ⟨some s,fs.filterMap id⟩

theorem train_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (L : Catalog D)
    {X : List (Row D)} (hx : ∀ x ∈ X, x ∈ S) :
    Holds B (fun c => Ready L.order (Failed S X) S c ∧ c.devices.length ≤ L.keys.length)
      (train lower L Q X) := by
  unfold train
  apply h.ask_empty.bind
  intro q hq
  cases q with
  | none =>
    refine ⟨⟨hq.sound,hq.complete,by simp,?_⟩,Nat.zero_le _⟩
    rintro _ _ _ ⟨x,hm,_⟩
    obtain ⟨_,he⟩ := hq.complete ⟨x,hm⟩
    contradiction
  | some s =>
    apply (batch_correct (xs := L.keys)
      (fun k _ => oneMap_correct hl h hs hn L hx (hq.sound s rfl) k)).bind
    intro fs hf
    refine ⟨⟨hq.sound,hq.complete,?_,?_⟩,(List.length_filterMap_le _ _).trans hf.length.le⟩
    · intro f hm
      obtain ⟨q,hq',he⟩ := List.mem_filterMap.mp hm
      obtain ⟨_,_,hr⟩ := hf.sound q hq'
      exact hr.safe f he
    · intro i a b hf'
      obtain ⟨q,hq',hr⟩ := hf.complete ⟨i,a,b⟩ (L.keys_complete _)
      obtain ⟨f,he,hf''⟩ := hr.covers hf'
      exact ⟨f,List.mem_filterMap.mpr ⟨q,hq',he⟩,hf''⟩

def accelerated (L : Catalog D) (test : Row D → Bool)
    (tag : Row D → ε) (c : Proposals D) : Oracle ε D where
  test := test
  ask p := (query L.order test c L.keys L.indices p).mapError tag

theorem accelerated_correct {L : Catalog D} {c : Proposals D} {X : List (Row D)}
    {tag : Row D → ε} (hc : Ready L.order (Failed S X) S c)
    {test : Row D → Bool} (ht : Decides S test) (hs : Stable m S)
    (hb : ∀ x, Failed S X x → B (tag x)) :
    Correct B S (accelerated L test tag c) := by
  refine ⟨ht,fun p => ?_⟩
  have h := query_correct hc ht hs L.keys_complete L.indices L.complete p
  dsimp only [accelerated]
  cases he : query L.order test c L.keys L.indices p with
  | error x => rw [he] at h; exact hb _ h
  | ok y => rw [he] at h; exact h

end Learning

end Holant.ClassicalSum

