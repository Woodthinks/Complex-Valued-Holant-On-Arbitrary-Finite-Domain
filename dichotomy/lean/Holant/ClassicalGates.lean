import Holant.ClassicalTraining

/-!
# Adding a join and duplicating occurrences

An equality on two occurrences is the union of one pin set per possible
common value. A temporary query therefore takes at most one previous-stage
query per such value. At the initial stage the occurrences of different
relations are independent, so pinning is a product of local queries.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε α : Type} {D : ι → Type} {S : Set (Row D)} {m : Malcev D}
  {Q : Oracle ε D} {B : ε → Prop} {n : ℕ}

structure Gate (D : ι → Type) where
  test : Row D → Bool
  options : List (Pins D)

namespace Gate

def applyTo (g : Gate D) (S : Set (Row D)) := {x ∈ S | g.test x = true}

structure Good (m : Malcev D) (g : Gate D) : Prop where
  options : ∀ x, g.test x = true ↔ ∃ p ∈ g.options, Meets p x
  stable : Stable m {x | g.test x = true}

variable {g : Gate D}

theorem Good.closed (h : Good m g) (hs : Stable m S) : Stable m (g.applyTo S) :=
  fun _ _ _ hx hy hz => ⟨hs hx.1 hy.1 hz.1,h.stable hx.2 hy.2 hz.2⟩

theorem Good.expand (h : Good m g) (p : Pins D) (S : Set (Row D)) :
    restrictTo (g.applyTo S) p =
      anyOf (fun q => restrictTo (restrictTo S q) p) g.options := by
  ext x
  constructor
  · rintro ⟨⟨hx,ht⟩,hp⟩
    obtain ⟨q,hq,he⟩ := (h.options x).mp ht
    exact ⟨q,hq,⟨hx,he⟩,hp⟩
  · rintro ⟨q,hq,⟨hx,he⟩,hp⟩
    exact ⟨⟨hx,(h.options x).mpr ⟨q,hq,he⟩⟩,hp⟩

variable [Fintype ι] [∀ i, DecidableEq (D i)]

def attach (g : Gate D) (Q : Oracle ε D) : Oracle ε D where
  test x := Q.test x && g.test x
  ask p := chooseFirst (fun q => (slice Q q).ask p) g.options

theorem Good.attach (h : Good m g) (hq : Correct B S Q) :
    Correct B (g.applyTo S) (g.attach Q) := by
  constructor
  · intro x
    simp only [Gate.attach,Bool.and_eq_true,hq.test x,applyTo,Set.mem_ofPred_eq]
  · intro p
    rw [h.expand]
    exact chooseFirst_correct (fun q _ => (slice_correct hq q).ask p)

end Gate

/-- Sequence independent witness queries, stopping at the first empty factor. -/
def collect : {n : ℕ} → (Fin n → Except ε (Option α)) → Except ε (Option (Fin n → α))
  | 0, _ => .ok (some Fin.elim0)
  | n+1, f => (f 0).bind fun q =>
      match q with
      | none => .ok none
      | some a => (collect (n := n) (fun i => f i.succ)).bind fun tail =>
        .ok (tail.map (fun xs => Fin.cases a xs))

structure Witness (P : α → Prop) (q : Option α) : Prop where
  sound : ∀ x, q = some x → P x
  complete : ∀ x, P x → ∃ y, q = some y

theorem collect_correct {P : Fin n → α → Prop} {f : Fin n → Except ε (Option α)}
    (h : ∀ i, Holds B (Witness (P i)) (f i)) :
    Holds B (Witness (fun x => ∀ i, P i (x i))) (collect f) := by
  induction n with
  | zero => exact ⟨fun _ _ i => Fin.elim0 i,fun _ _ => ⟨_,rfl⟩⟩
  | succ n ih =>
    rw [collect]
    apply (h 0).bind
    intro q hq
    cases q with
    | none =>
      refine ⟨by simp,?_⟩
      intro x hx
      obtain ⟨_,he⟩ := hq.complete _ (hx 0)
      contradiction
    | some a =>
      apply (ih (P := fun i => P i.succ) (f := fun i => f i.succ)
        (fun i => h i.succ)).bind
      intro tail ht
      constructor
      · intro x hx
        obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
        intro i
        cases i using Fin.cases with
        | zero => exact hq.sound a rfl
        | succ j => exact ht.sound ys hy j
      · intro x hx
        obtain ⟨ys,hy⟩ := ht.complete (fun i => x i.succ) (fun i => hx i.succ)
        exact ⟨_,Option.map_eq_some_iff.mpr ⟨ys,hy,rfl⟩⟩

abbrev Copies (D : ι → Type) (n : ℕ) := fun p : Fin n × ι => D p.2

def read (x : Row (Copies D n)) (i : Fin n) : Row D := fun j => x (i,j)
def unpack (p : Pins (Copies D n)) (i : Fin n) : Pins D := fun j => p (i,j)
def assemble (x : Fin n → Row D) : Row (Copies D n) := fun p => x p.1 p.2

def lifted (m : Malcev D) (n : ℕ) : Malcev (Copies D n) where
  op p := m.op p.2
  left p := m.left p.2
  right p := m.right p.2

def bundle (R : Fin n → Set (Row D)) : Set (Row (Copies D n)) :=
  {x | ∀ i, read x i ∈ R i}

def independent (Q : Fin n → Oracle ε D) : Oracle ε (Copies D n) where
  test x := (List.finRange n).all (fun i => (Q i).test (read x i))
  ask p := (collect (fun i => (Q i).ask (unpack p i))).bind fun q => .ok (q.map assemble)

theorem bundle_stable {R : Fin n → Set (Row D)} (h : ∀ i, Stable m (R i)) :
    Stable (lifted m n) (bundle R) :=
  fun _ _ _ hx hy hz i => h i (hx i) (hy i) (hz i)

theorem bundle_width {R : Fin n → Set (Row D)} {d : ℕ} (h : ∀ i, Narrow (R i) d) :
    Narrow (bundle R) d := by
  rintro ⟨i,j⟩
  obtain ⟨A,ha,he⟩ := h i j
  exact ⟨A,ha,fun x hx => he _ (hx i)⟩

theorem independent_correct {R : Fin n → Set (Row D)} {Q : Fin n → Oracle ε D}
    (h : ∀ i, Correct B (R i) (Q i)) : Correct B (bundle R) (independent Q) := by
  constructor
  · intro x
    simp only [independent,List.all_eq_true,List.mem_finRange,forall_true_left]
    exact forall_congr' (fun i => (h i).test (read x i))
  · intro p
    have hf (i : Fin n) : Holds B (Witness (fun x => x ∈ restrictTo (R i) (unpack p i)))
        ((Q i).ask (unpack p i)) :=
      ((h i).ask _).mono (fun _ hq => ⟨hq.sound,fun x hx => hq.complete ⟨x,hx⟩⟩)
    apply (collect_correct (P := fun i x => x ∈ restrictTo (R i) (unpack p i))
      (f := fun i => (Q i).ask (unpack p i)) hf).bind
    intro q hq
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ⟨fun i => (hq.sound _ hy i).1,fun t => (hq.sound _ hy t.1).2 t.2⟩
    · rintro ⟨x,hx,hp⟩
      obtain ⟨y,hy⟩ := hq.complete (read x) (fun i => ⟨hx i,fun j => hp (i,j)⟩)
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨y,hy,rfl⟩⟩

variable [DecidableEq ι] [∀ i, DecidableEq (D i)]

def identify (L : Catalog D) (k : Fin (n+1)) (j : ι) : Gate (Copies D (n+1)) where
  test x := decide (x (k,j) = x (0,j))
  options := (L.values j).map (fun a =>
    combine (onlyAt (D := Copies D (n+1)) (k,j) a) (onlyAt (0,j) a))

theorem identify_good (m : Malcev D) (L : Catalog D) (k : Fin (n+1)) (j : ι) :
    Gate.Good (lifted m (n+1)) (identify L k j) := by
  constructor
  · intro x
    change decide (x (k,j) = x (0,j)) = true ↔ _
    rw [decide_eq_true_iff]
    constructor
    · intro he
      exact ⟨_,List.mem_map.mpr ⟨_,L.full j (x (k,j)),rfl⟩,
        meets_combine (meets_at.mpr rfl) (meets_at.mpr he.symm)⟩
    · rintro ⟨q,hq,hx⟩
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
      let z : Row (Copies D (n+1)) :=
        fun t => imageRow j (fun _ => a) (read x t.1) t.2
      have hz (i : Fin (n+1)) : Meets (onlyAt (i,j) a) z :=
        meets_at.mpr (by simp only [z,imageRow,Function.update_self])
      exact (meets_at.mp (meets_first hx)).trans
        (meets_at.mp (meets_second (hz k) (hz 0) hx)).symm
  · intro x y z hx hy hz
    simp only [identify,Set.mem_ofPred_eq,decide_eq_true_eq,mix,lifted] at hx hy hz ⊢
    rw [hx,hy,hz]

def joins (L : Catalog D) (n : ℕ) : List (Gate (Copies D (n+1))) :=
  (List.finRange (n+1)).flatMap fun k => L.indices.map (identify L k)

theorem joins_good (m : Malcev D) (L : Catalog D) (n : ℕ) :
    ∀ g ∈ joins L n, Gate.Good (lifted m (n+1)) g := by
  intro g hg
  obtain ⟨k,_,he⟩ := List.mem_flatMap.mp hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  exact identify_good m L k j

def joined (S : Set (Row D)) (gs : List (Gate D)) : Set (Row D) :=
  {x ∈ S | ∀ g ∈ gs, g.test x = true}

def copiesOf (n : ℕ) (x : Row D) : Row (Copies D n) := fun p => x p.2
def samePins (n : ℕ) (p : Pins D) : Pins (Copies D n) := fun t => p t.2

theorem joins_iff (L : Catalog D) (R : Fin (n+1) → Set (Row D))
    (x : Row (Copies D (n+1))) :
    x ∈ joined (bundle R) (joins L n) ↔
      read x 0 ∈ allOf R ∧ x = copiesOf (n+1) (read x 0) := by
  constructor
  · rintro ⟨hx,hg⟩
    have he (k : Fin (n+1)) (j : ι) : x (k,j) = x (0,j) := by
      have h' := hg (identify L k j) (List.mem_flatMap.mpr
        ⟨k,List.mem_finRange _,List.mem_map.mpr ⟨j,L.complete j,rfl⟩⟩)
      exact of_decide_eq_true h'
    refine ⟨fun k => ?_,funext fun t => he t.1 t.2⟩
    rw [← show read x k = read x 0 from funext (he k)]
    exact hx k
  · rintro ⟨hx,he⟩
    have he' (k : Fin (n+1)) (j : ι) : x (k,j) = x (0,j) := congrFun he (k,j)
    refine ⟨fun k => ?_,?_⟩
    · rw [show read x k = read x 0 from funext (he' k)]
      exact hx k
    · intro g hg
      obtain ⟨k,_,h⟩ := List.mem_flatMap.mp hg
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact decide_eq_true (he' k j)

theorem joins_size (L : Catalog D) (n : ℕ) :
    (joins L n).length = (n+1) * L.indices.length := by
  simp [joins,List.length_flatMap]

end Learning

end Holant.ClassicalSum

