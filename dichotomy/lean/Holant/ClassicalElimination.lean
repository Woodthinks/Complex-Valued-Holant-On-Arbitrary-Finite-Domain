import Holant.ClassicalRows
import Holant.ClassicalSweep

/-!
# Uniform elimination of a scalar coordinate

A completion oracle on the old support gives an oracle on its projection.
The direction sweep supplies all representatives and pinning oracles for
individual directions and the surviving union. Multipliers are stored once.
Entry programs compose, leaving a single query to the original table.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

variable {ι : Type} {D : ι → Type} {Z K X Y W : Type}

/-- Attach the variable to be eliminated as the fresh index none. -/
def Extend (D : ι → Type) (Z : Type) : Option ι → Type
  | none => Z
  | some i => D i

def join (x : Row D) (z : Z) : Row (Extend D Z)
  | none => z
  | some i => x i

def drop (x : Row (Extend D Z)) : Row D := fun i => x (some i)

def liftPins (p : Pins D) : Pins (Extend D Z)
  | none => none
  | some i => p i

theorem join_drop (x : Row (Extend D Z)) : join (drop x) (x none : Z) = x := by
  funext i
  cases i <;> rfl

def projection (Q : Search (Extend D Z)) : Search D :=
  fun p => (Q (liftPins p)).map drop

theorem projection_correct (S : Set (Row (Extend D Z))) (Q : Search (Extend D Z))
    (hQ : Searches S Q) : Searches {x | ∃ z : Z, join x z ∈ S} (projection Q) := by
  constructor
  · intro p x hx
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hs,hp⟩ := hQ.sound _ _ hu
    refine ⟨⟨u none,?_⟩,fun i => hp (some i)⟩
    exact Eq.mpr (congrArg (fun y => y ∈ S) (join_drop u)) hs
  · rintro p x ⟨⟨z,hz⟩,hp⟩
    have hh : Meets (liftPins p) (join x z) := by
      intro i
      cases i with
      | none => exact Or.inl rfl
      | some i => exact hp i
    obtain ⟨u,hu⟩ := hQ.complete _ _ ⟨hz,hh⟩
    exact ⟨drop u,Option.map_eq_some_iff.mpr ⟨u,hu,rfl⟩⟩

def fullPins (x : Row D) : Pins D := fun i => some (x i)

def membership (Q : Search D) (x : Row D) : Bool := (Q (fullPins x)).isSome

theorem membership_correct {Q : Search D} {S : Set (Row D)} (hQ : Searches S Q)
    (x : Row D) : membership Q x = true ↔ x ∈ S := by
  unfold membership
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hs,h⟩ := hQ.sound _ y hy
    have hxy : x = y := by
      funext i
      simpa [fullPins] using h i
    exact hxy.symm ▸ hs
  · exact fun hx => hQ.complete _ x ⟨hx, fun _ => Or.inr rfl⟩

/-- Runtime data after compilation. The table supplying entries is a
separate argument of run, so composing these programs preserves one call. -/
structure Program (X Y K : Type) where
  query : X → Option (Y × K)

namespace Program

variable [Field K]

def run (P : Program X Y K) (f : Y → K) : X → K :=
  fun x => read (P.query x) f

def identity (X K : Type) [One K] : Program X X K :=
  ⟨fun x => some (x,1)⟩

theorem run_identity (f : X → K) : (identity X K).run f = f := by
  funext x
  simp [identity, run, read]

def thenRun (P : Program X Y K) (Q : Program Y W K) : Program X W K :=
  ⟨fun x => (P.query x).bind fun p =>
    (Q.query p.1).map fun q => (q.1,q.2 * p.2)⟩

theorem run_thenRun (P : Program X Y K) (Q : Program Y W K) (f : W → K) :
    (P.thenRun Q).run f = P.run (Q.run f) := by
  funext x
  rcases h : P.query x with _ | ⟨y,r⟩
  · simp [run,thenRun,h,read]
  · rcases e : Q.query y with _ | ⟨z,s⟩ <;> simp [run,thenRun,h,e,read,mul_assoc]

theorem one_call (P : Program X Y K) (x : X) (f g : Y → K)
    (h : ∀ y c, P.query x = some (y,c) → f y = g y) :
    P.run f x = P.run g x := read_agrees _ _ _ h

end Program

section Compilation

variable [Field K] [DecidableEq K] [Fintype Z]

/-- A single stored lookup record contains a membership test and the
chosen entry and multiplier. -/
abbrev Record (X Z K : Type) := (X → Bool) × Option (Z × K)

def store (order : List Z) (F : X → Z → K) (members : X → X → Bool)
    (reps : List X) : List (Record X Z K) :=
  reps.map fun r => (members r, advice order (F r))

def pick (data : List (Record X Z K)) (x : X) : Option (Z × K) :=
  (data.find? fun r => r.1 x).bind Prod.snd

def compile (data : List (Record X Z K)) (ρ : X → Z → Y) : Program X Y K :=
  ⟨fun x => (pick data x).map fun p => (ρ x p.1,p.2)⟩

theorem pick_store (order : List Z) (F : X → Z → K) (members : X → X → Bool)
    (reps : List X) (x : X) :
    pick (store order F members reps) x = lookup order F members reps x := by
  unfold pick store lookup
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases reps.find? (fun r => members r x) <;> rfl

omit [DecidableEq K] [Fintype Z] in
theorem run_compile (data : List (Record X Z K)) (ρ : X → Z → Y)
    (f : Y → K) (x : X) :
    (compile data ρ).run f x = read (pick data x) (fun z => f (ρ x z)) := by
  change read ((pick data x).map (fun p => (ρ x p.1,p.2))) f = _
  cases pick data x with
  | none => rfl
  | some p => cases p; rfl

end Compilation

section Uniform

variable [Field K] [DecidableEq K] [Fintype Z]
variable [Fintype ι] [∀ i, DecidableEq (D i)]

def active (F : Row D → Z → K) : Set (Row D) := {x | Live (F x)}

def colorOf (order : List Z) (F : Row D → Z → K) : Row D → Z → K :=
  fun x => direction order (F x)

def partialSum (F : Row D → Z → K) (x : Row D) := ∑ z, F x z

def sumSupport (F : Row D → Z → K) := {x | partialSum F x ≠ 0}

variable (o : OrderOf ι) (letters : (i : ι) → List (D i)) (order : List Z)

def classQuery (Q : Search D) (F : Row D → Z → K) (r : Row D) : Search D :=
  select o letters Q (colorOf order F) (fun x => decide (colorOf order F x = colorOf order F r))

def unionQuery (Q : Search D) (F : Row D → Z → K) : Search D :=
  select o letters Q (colorOf order F) fun x => (advice order (F x)).isSome

variable {F : Row D → Z → K} {Q : Search D} {m : Malcev D}

theorem classQuery_correct (hQ : Searches (active F) Q) (hL : ∀ i a, a ∈ letters i)
    (h : Congruence m (active F) (colorOf order F)) (r : Row D) :
    Searches {x ∈ active F | colorOf order F x = colorOf order F r}
      (classQuery o letters order Q F r) := by
  let accept := fun x => decide (colorOf order F x = colorOf order F r)
  have he : ∀ x ∈ active F, ∀ y ∈ active F, colorOf order F x = colorOf order F y →
      accept x = accept y := by
    intro x _ y _ hxy
    simp [accept,hxy]
  simpa only [classQuery,accept,decide_eq_true_eq] using select_correct o letters hQ hL h accept he

omit [Fintype ι] [∀ i, DecidableEq (D i)] in
theorem nonzero_sum_live (x : Row D) (h : partialSum F x ≠ 0) : x ∈ active F := by
  by_contra hn
  have hz (z : Z) : F x z = 0 := by
    by_contra hne
    exact hn ⟨z,hne⟩
  exact h (by simp [partialSum,hz])

theorem unionQuery_correct (hQ : Searches (active F) Q) (hL : ∀ i a, a ∈ letters i)
    (all : ∀ z, z ∈ order) (h : Congruence m (active F) (colorOf order F)) :
    Searches (sumSupport F) (unionQuery o letters order Q F) := by
  let accept := fun x => (advice order (F x)).isSome
  have he : ∀ x ∈ active F, ∀ y ∈ active F, colorOf order F x = colorOf order F y →
      accept x = accept y := by
    intro x hx y hy hxy
    exact congrArg Option.isSome (advice_equal all hx hy hxy)
  have hs : sumSupport F = {x ∈ active F | accept x = true} := by
    ext x
    change partialSum F x ≠ 0 ↔ x ∈ active F ∧ (advice order (F x)).isSome = true
    rw [advice_survives all]
    exact ⟨fun h => ⟨nonzero_sum_live x h,h⟩, fun h => h.2⟩
  rw [hs]
  exact select_correct o letters hQ hL h accept he

/-- Correct cached membership tests for the represented classes. -/
def ClassTests (F : Row D → Z → K) (reps : List (Row D)) (hit : Row D → Row D → Bool) : Prop :=
  ∀ r ∈ reps, ∀ x, hit r x = true ↔ x ∈ active F ∧ colorOf order F x = colorOf order F r

theorem classTests_available (hQ : Searches (active F) Q) (hL : ∀ i a, a ∈ letters i)
    (h : Congruence m (active F) (colorOf order F)) (reps : List (Row D)) :
    ClassTests order F reps (fun r => membership (classQuery o letters order Q F r)) :=
  fun r _ x => membership_correct (classQuery_correct o letters order hQ hL h r) x

omit [∀ i, DecidableEq (D i)] in
/-- A single elimination step. Any replacement of the class oracles by
equivalent compiled membership tests gives the same result. -/
theorem step_correct (ρ : Row D → Z → Y) (f : Y → K)
    (hf : ∀ x z, f (ρ x z) = F x z)
    (hQ : Searches (active F) Q) (hL : ∀ i a, a ∈ letters i)
    (all : ∀ z, z ∈ order) (h : Congruence m (active F) (colorOf order F))
    (hit : Row D → Row D → Bool)
    (ht : ClassTests order F (sweep o letters Q (colorOf order F)) hit) :
    (compile (store order F hit (sweep o letters Q (colorOf order F))) ρ).run f = partialSum F := by
  let reps := sweep o letters Q (colorOf order F)
  have test : ∀ r ∈ reps, ∀ x, hit r x = true ↔
      Live (F r) ∧ Live (F x) ∧ direction order (F r) = direction order (F x) := by
    intro r hr x
    have hl : r ∈ active F := level_sound o letters _ hQ _ hr
    rw [ht r hr x]
    exact ⟨fun ⟨hx,he⟩ => ⟨hl,hx,he.symm⟩,fun ⟨_,hx,he⟩ => ⟨hx,he.symm⟩⟩
  have cover : ∀ x, Live (F x) → ∃ r ∈ reps, hit r x = true := by
    intro x hx
    obtain ⟨r,hr,he⟩ := sweep_covers o letters _ hQ hL (h.exchange o) x hx
    exact ⟨r,hr,(ht r hr x).mpr ⟨hx,he.symm⟩⟩
  funext x
  rw [run_compile,pick_store]
  simp only [hf]
  exact lookup_correct all F hit reps test cover x

theorem step_size {b d : ℕ} (hQ : Searches (active F) Q)
    (hC : FewColors (active F) (colorOf order F) b)
    (hL : ∀ i, (letters i).length ≤ d) (hit : Row D → Row D → Bool) :
    (store order F hit (sweep o letters Q (colorOf order F))).length ≤ b ∧
    requests o letters Q (colorOf order F) ≤ 1 + Fintype.card ι * (b*d) ∧
    ∀ p : Pins D, requests o letters (restricted Q p) (colorOf order F) ≤
      1 + Fintype.card ι * (b*d) := by
  refine ⟨?_,requests_bound o letters _ hQ hC hL,select_requests o letters hQ hC hL⟩
  unfold store
  rw [List.length_map]
  exact level_length o letters _ hQ hC _

end Uniform

end Holant.ClassicalSum

