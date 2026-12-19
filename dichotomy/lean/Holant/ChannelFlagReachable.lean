import Holant.ChannelFlagSigned

/-!
# Propagation of registration and simultaneous splitting

The link relation carries a sign at each endpoint, expressing which
copy of the carrier is in use. Registration travels in either direction.
Only components disjoint from the registered positions require a choice
of orientation or a bound on the projective paths.
-/


set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

abbrev Links (K : Type) [Field K] (X : J → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :=
  ∀ i j, Bool → Bool → Map K (X i) (X j) → Prop

inductive Tether (E : Links K X) (Seed : J → Prop) : J → Prop where
  | base {i} : Seed i → Tether E Seed i
  | arrive {i j a b A} : E i j a b A → Tether E Seed i → Tether E Seed j
  | depart {i j a b A} : E i j a b A → Tether E Seed j → Tether E Seed i

def unbound (E : Links K X) (Seed : J → Prop) : Edges K X :=
  fun i j A => ¬Tether E Seed i ∧ ∃ a b, E i j a b A

def Oriented (E : Links K X) (Seed : J → Prop) (s : J → Bool) :=
  ∀ i j a b A, E i j a b A → ¬Tether E Seed i → s i = a ∧ s j = b

abbrev Frames (K : Type) [Field K] (X : J → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :=
  ∀ i, (Matrix (X i) (X i) K)ˣ

def framedAt (g : Frames K X) {i j : J} (a b : Bool) (A : Map K (X i) (X j)) :=
  framed (face a (g i)) (face b (g j)) A

def Kept (E : Links K X) (w : ∀ i, X i → ℝ) (g : Frames K X) :=
  ∀ i j a b A, E i j a b A →
    Filtered (turn a (w i)) (turn b (w j)) (framedAt g a b A)

def Fixed (E : Links K X) (w : ∀ i, X i → ℝ) (g : Frames K X) :=
  ∀ i j a b A, E i j a b A → ∀ x y, (framedAt g a b A).val x y ≠ 0 →
    turn b (w j) x = turn a (w i) y

variable {E : Links K X} {Seed : J → Prop} {w : ∀ i, X i → ℝ}
    {g : Frames K X} {s : J → Bool}

theorem Tether.zero (h : Kept E w g) (hz : ∀ i, Seed i → ∀ x, w i x = 0)
    {i : J} (ht : Tether E Seed i) : ∀ x, w i x = 0 := by
  induction ht with
  | base t => exact hz _ t
  | arrive e _ ih =>
    have t := propagated (h _ _ _ _ _ e)
    rw [turned_zero,turned_zero] at t
    exact t.mp ih
  | depart e _ ih =>
    have t := propagated (h _ _ _ _ _ e)
    rw [turned_zero,turned_zero] at t
    exact t.mpr ih

theorem oriented_split {N : ℕ} (ho : Oriented E Seed s)
    (hb : (paths (unbound E Seed)).Limited N) (hp : N < ringChar K)
    (hc : ∀ i, ∑ x, w i x = 0) (h : Kept E w g)
    (hz : ∀ i, Seed i → ∀ x, w i x = 0) :
    ∃ B : Frames K X, (∀ i, Triangular.Iso (w i) (w i) (B i)) ∧ Fixed E w (B*g) := by
  let z (i : J) := turn (s i) (w i)
  let q (i : J) := face (s i) (g i)
  have hc' (i : J) : ∑ x, z i x = 0 := turn_sum _ (hc i)
  have hs (i j : J) (A : Map K (X i) (X j)) (e : unbound E Seed i j A) :
      Down (z i) (z j) (twist q A).val := by
    obtain ⟨hu,a,b,ha⟩ := e
    obtain ⟨rfl,rfl⟩ := ho _ _ _ _ _ ha hu
    exact (h _ _ _ _ _ ha).1
  obtain ⟨r,hr,he⟩ := split_pairs q hb hp hc' hs
  refine ⟨fun i => face (s i) (r i),fun i => ?_,fun i j a b A e x y ht => ?_⟩
  · have e := face_iso (s i) (hr i)
    unfold z at e
    rwa [turn_twice] at e
  by_cases hl : Tether E Seed i
  · have hr' := hl.arrive e
    exact ((turned_zero b).mpr (hr'.zero h hz) x).trans
      ((turned_zero a).mpr (hl.zero h hz) y).symm
  obtain ⟨rfl,rfl⟩ := ho _ _ _ _ _ e hl
  apply he i j A ⟨hl,_,_,e⟩ x y
  simp only [framedAt,Pi.mul_apply,face_mul,face_twice] at ht
  exact ht


end Link
end Holant.Channel.Filtration