import Holant.ClassicalTransitions

/-!
# Auditing tentative unary transitions

A tentative map carries a procedure locating a counterexample for the
original sample if the map ever fails. Composition descends through the
first failing factor. Thus an audit can report a row of the original
relation even after several successive pins.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι α β ε : Type} {D : ι → Type}

/-- A computation either answers the request or supplies a useful failure. -/
def Holds (B : ε → Prop) (P : α → Prop) : Except ε α → Prop
  | .error e => B e
  | .ok x => P x

namespace Holds

variable {B : ε → Prop} {P : α → Prop} {Q : β → Prop}

theorem bind {r : Except ε α} (h : Holds B P r) {k : α → Except ε β}
    (hk : ∀ x, P x → Holds B Q (k x)) : Holds B Q (r.bind k) := by
  cases r with
  | error e => exact h
  | ok x => exact hk x h

theorem mono {P' : α → Prop} {r : Except ε α} (h : Holds B P r)
    (h' : ∀ x, P x → P' x) : Holds B P' r := by
  cases r with
  | error e => exact h
  | ok x => exact h' x h

end Holds

/-- Only the two components are stored. No ternary operation is used. -/
structure Device (D : ι → Type) where
  table : Table D
  blame : Row D → Row D

structure Proposals (D : ι → Type) where
  seed : Option (Row D)
  devices : List (Device D)

def Decides (S : Set (Row D)) (test : Row D → Bool) := ∀ x, test x = true ↔ x ∈ S

namespace Device

def run (f : Device D) := act f.table

def basic (f : Table D) : Device D := ⟨f,id⟩

def initial (D : ι → Type) := basic (identity D)

def after (f : Device D) (test : Row D → Bool) (g : Device D) : Device D where
  table := compose f.table g.table
  blame x := if test (g.run x) then f.blame (g.run x) else g.blame x

theorem after_run (f g : Device D) (test : Row D → Bool) (x : Row D) :
    (f.after test g).run x = f.run (g.run x) := rfl

def Safe (B : Row D → Prop) (S : Set (Row D)) (f : Device D) :=
  ∀ x ∈ S, f.run x ∉ S → B (f.blame x)

variable {B : Row D → Prop} {S : Set (Row D)} {f g : Device D} {test : Row D → Bool}

theorem initial_safe : Safe B S (initial D) := fun _ hx h => False.elim (h hx)

theorem Safe.after (hf : Safe B S f) (ht : Decides S test) (hg : Safe B S g) :
    Safe B S (f.after test g) := by
  intro x hx he
  rw [after_run] at he
  change B (if test (g.run x) then _ else _)
  split
  next hy => exact hf _ ((ht _).mp hy) he
  next hy => exact hg _ hx (mt (ht _).mpr hy)

theorem Safe.pin (hf : Safe B S f) {l : ι} {s : D l} (he : f.table ⟨l,s⟩ = s) :
    Safe B (fixValue S l s) f := by
  rintro x ⟨hx,hxl⟩ h
  apply hf x hx
  exact fun hy => h ⟨hy,by rw [run,act,hxl,he]⟩

end Device

variable [Fintype ι] (o : OrderOf ι) (B : Row D → Prop) (S : Set (Row D))

structure Ready (c : Proposals D) : Prop where
  sound : ∀ x, c.seed = some x → x ∈ S
  seeded : S.Nonempty → ∃ x, c.seed = some x
  safe : ∀ f ∈ c.devices, Device.Safe B S f
  covers : ∀ i a b, Fork o S i a b → ∃ f ∈ c.devices, Moves o f.table i a b

structure Valid (u : Row D) (r : ℕ) (f : Device D) : Prop where
  safe : Device.Safe B S f
  fixed : FixedBefore o r f.table
  live : f.run u ∈ S

variable {C : Type} [DecidableEq C] (u : Row D) (r : ℕ) (color : Row D → C)

structure Frontier (k : ℕ) (xs : List (Device D)) : Prop where
  valid : ∀ f ∈ xs, Valid o B S u r f
  reaches : ∀ y ∈ S, Prefix o r u y →
    ∃ f ∈ xs, ∃ z ∈ S, Prefix o k (f.run u) z ∧ color z = color y

variable [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
variable (test : Row D → Bool) (c : Proposals D)

/-- Every tested map is applied to the same live starting row. -/
def inspect (xs : List (Device D)) : Except (Row D) (List (Device D)) :=
  match xs.find? (fun f => !(test (f.run u))) with
  | some f => .error (f.blame u)
  | none => .ok xs

def expand (k : ℕ) (xs : List (Device D)) :=
  xs.flatMap fun g => (c.devices.filter fun f => decide (FixedBefore o k f.table)).map
    fun f => f.after test g

def sweep : ℕ → Except (Row D) (List (Device D))
  | 0 => .ok [Device.initial D]
  | k+1 =>
    if r ≤ k then
      (sweep k).bind fun xs =>
        (inspect u test (expand o test c k xs)).bind fun ys =>
          .ok (retain (fun g => color (g.run u)) ys)
    else .ok [Device.initial D]

variable {o B S u r color test c}

omit [Fintype ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem inspect_correct (ht : Decides S test) (hu : u ∈ S)
    {xs : List (Device D)} (h : ∀ f ∈ xs, Device.Safe B S f) :
    Holds B (fun ys => ys = xs ∧ ∀ f ∈ ys, f.run u ∈ S) (inspect u test xs) := by
  unfold inspect
  cases he : xs.find? (fun f => !(test (f.run u))) with
  | none =>
    refine ⟨rfl,fun f hf => (ht _).mp ?_⟩
    by_contra h'
    exact List.find?_eq_none.mp he f hf (by simp [h'])
  | some f =>
    exact (h f (List.mem_of_find?_eq_some he)) u hu (fun h' => by
      have hn := List.find?_some he
      simp [(ht _).mpr h'] at hn)

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [DecidableEq C] in
theorem initial_frontier (o : OrderOf ι) (B : Row D → Prop) (color : Row D → C)
    (hu : u ∈ S) {k : ℕ} (hk : k ≤ r) :
    Frontier o B S u r color k [Device.initial D] := by
  constructor
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨Device.initial_safe,fun _ _ _ => rfl,hu⟩
  · intro y hy hp
    exact ⟨_,List.mem_singleton_self _,y,hy,fun i hi => hp i (hi.trans_le hk),rfl⟩

omit [DecidableEq C] in
theorem expand_maps (hc : Ready o B S c) (ht : Decides S test)
    {k : ℕ} (hr : r ≤ k) {xs : List (Device D)} (hx : Frontier o B S u r color k xs)
    (f : Device D) (hf : f ∈ expand o test c k xs) :
    Device.Safe B S f ∧ FixedBefore o r f.table := by
  obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨hm,hb⟩ := List.mem_filter.mp ha
  have hfix : FixedBefore o k a.table := of_decide_eq_true hb
  have hgv := hx.valid _ hg
  exact ⟨(hc.safe _ hm).after ht hgv.safe,
    fun i hi x => (hfix i (hi.trans_le hr) _).trans (hgv.fixed i hi x)⟩

theorem expand_correct (hc : Ready o B S c) (ht : Decides S test)
    (hex : ClassExchange o S color) {k : ℕ} (hr : r ≤ k) (hk : k < Fintype.card ι)
    {xs : List (Device D)} (hx : Frontier o B S u r color k xs)
    (hv : ∀ f ∈ expand o test c k xs, f.run u ∈ S) :
    Frontier o B S u r color (k+1)
      (retain (fun g => color (g.run u)) (expand o test c k xs)) := by
  constructor
  · intro f hf
    have hm := retain_subset _ hf
    obtain ⟨ha,hb⟩ := expand_maps hc ht hr hx _ hm
    exact ⟨ha,hb,hv f hm⟩
  · intro y hy hp
    obtain ⟨g,hg,z,hz,he,hyz⟩ := hx.reaches y hy hp
    obtain ⟨i,hi⟩ := o.surjective ⟨k,hk⟩
    have hi' : (o i).val = k := congrArg Fin.val hi
    have hfork : Fork o S i (g.run u i) (z i) :=
      ⟨_,(hx.valid _ hg).live,_,hz,hi'.symm ▸ he,rfl,rfl⟩
    obtain ⟨f,hf,hfix,hstep⟩ := hc.covers _ _ _ hfork
    have hm : f.after test g ∈ expand o test c k xs := by
      refine List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr
        ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true ?_⟩,rfl⟩⟩
      rw [← hi']
      exact hfix
    have hn : Prefix o (k+1) ((f.after test g).run u) z := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
      · exact (hfix j (hi'.symm ▸ hj) _).trans (he j hj)
      · have hji := o.injective (Fin.ext (hj.trans hi'.symm))
        subst j
        exact hstep
    obtain ⟨d,hd,hcolor⟩ := retain_color (fun g => color (g.run u)) hm
    obtain ⟨w,hw,hw',he'⟩ := hex _ _ (hv _ hm) _ (hv _ (retain_subset _ hd)) _ hz hcolor hn
    exact ⟨d,hd,w,hw,hw',he'.trans hyz⟩

theorem sweep_correct (hc : Ready o B S c) (ht : Decides S test)
    (hex : ClassExchange o S color) (hu : u ∈ S) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Holds B (Frontier o B S u r color k) (sweep o u r color test c k) := by
  induction k with
  | zero => exact initial_frontier o B color hu (Nat.zero_le _)
  | succ k ih =>
    rw [sweep]
    split
    next hr =>
      apply (ih (Nat.le_of_succ_le hk)).bind
      intro xs hx
      have hh := inspect_correct ht hu (fun f hf => (expand_maps hc ht hr hx f hf).1)
      apply hh.bind
      rintro ys ⟨rfl,hv⟩
      exact expand_correct hc ht hex hr hk hx hv
    next hr => exact initial_frontier o B color hu (Nat.lt_of_not_ge hr)

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [DecidableEq C] in
/-- At the final level the target has exactly the color of a stored map. -/
theorem Frontier.exact {xs : List (Device D)}
    (h : Frontier o B S u r color (Fintype.card ι) xs) {y : Row D}
    (hy : y ∈ S) (he : Prefix o r u y) :
    ∃ f ∈ xs, color (f.run u) = color y := by
  obtain ⟨f,hf,z,_,hp,hc⟩ := h.reaches y hy he
  have h' : f.run u = z := funext (fun i => hp i (o i).isLt)
  exact ⟨f,hf,(congrArg _ h').trans hc⟩

end Learning

end Holant.ClassicalSum

