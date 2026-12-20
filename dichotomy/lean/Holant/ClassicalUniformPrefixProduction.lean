import Holant.ClassicalUniformCenterPacketPrefix
import Holant.ClassicalUniformCenterPhysical
import Holant.ClassicalUniformPrefixOrder

/-! The rank tests are evaluated separately on each branch, while the
list of physical prefix gates is fixed before the branch is selected. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed Slot.Hilbert History Change
open scoped Classical MatrixOrder ComplexOrder

variable {I C D X : Type} [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (h : History S)

/-- The local flag is computed from the rank pattern of the branch. -/
def rankPrefixFlag (R : h.J → Ranks I) (j i : I) (s : Finset I) : h.J → Bool :=
  fun z => decide (1 < (R z).dim j ∧ (R z).independent j s ∧
    (R z).dependent j (insert i s) ∧ (R z).independent j {i})

/-- All branches use the same list of prefixes and positions. -/
def orderedPrefixFlags (R : h.J → Ranks I) (j : I) : Finset I → List I → List (h.J → Bool)
  | _, [] => []
  | s, i :: xs => rankPrefixFlag h R j i s :: orderedPrefixFlags R j (insert i s) xs

omit [DecidableEq D] [Nonempty D] in
theorem orderedPrefixFlags_available
    (R : h.J → Ranks I) (j : I) (s : Finset I) (xs : List I)
    {P : (h.J → Bool) → Prop}
    (each : ∀ s i, P (rankPrefixFlag h R j i s)) :
    ∀ flag ∈ orderedPrefixFlags h R j s xs, P flag := by
  induction xs generalizing s with
  | nil => simp [orderedPrefixFlags]
  | cons i xs ih =>
      intro flag member
      simp only [orderedPrefixFlags,List.mem_cons] at member
      rcases member with eq|member
      · subst flag
        exact each s i
      · exact ih (insert i s) flag member

omit [DecidableEq D] [Nonempty D] in
theorem orderedPrefixFlags_contains (R : h.J → Ranks I) (j : I)
    (s : Finset I) (before : List I) (i : I) (after : List I) :
    rankPrefixFlag h R j i (prefixSet s before) ∈
      orderedPrefixFlags h R j s (before ++ i :: after) := by
  induction before generalizing s with
  | nil => simp [prefixSet,orderedPrefixFlags]
  | cons x before ih =>
      simp only [List.cons_append,orderedPrefixFlags,List.mem_cons]
      right
      simpa [prefixSet_cons] using ih (insert x s)

omit [DecidableEq D] [Nonempty D] in
theorem prefixFlag_true_of_member (initial : h.J → Bool) (stages : List (h.J → Bool))
    (z : h.J) (flag : h.J → Bool) (member : flag ∈ stages) (trueFlag : flag z = true) :
    prefixFlag h initial stages z = true := by
  have keep (xs : List (h.J → Bool)) :
      xs.foldl (fun value flag => value || flag z) true = true := by
    induction xs with
    | nil => rfl
    | cons f xs ih => simpa using ih
  induction stages generalizing initial with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      rcases member with eq|member
      · subst first
        simp only [prefixFlag,List.foldl_cons,trueFlag,Bool.or_true]
        exact keep rest
      · simpa [prefixFlag,List.foldl_cons] using
          ih (fun y => initial y || first y) member

omit [DecidableEq D] [Nonempty D] in
/-- For every unpaired nontrivial branch, the same fixed full order
forces the combined prefix center to be complete. -/
theorem orderedPrefixFlag_complete (R : h.J → Ranks I) (z : h.J) (j : I)
    (nontrivial : 1 < (R z).dim j)
    (unpaired : ∀ i, i ≠ j → (R z).rank {j,i} ≠ 1)
    (xs : List I) (enumerates : xs.toFinset = ({j} : Finset I)ᶜ) :
    prefixFlag h (fun _ => false) (orderedPrefixFlags h R j ∅ xs) z = true := by
  obtain ⟨before,i,after,split,ine,_,_,prior,changed⟩ :=
    (R z).full_first_in_order j nontrivial xs enumerates
  have pair : (R z).independent j {i} :=
    ((R z).pair nontrivial ine).resolve_right
      (fun h => unpaired i ine (by simpa [Finset.pair_comm] using h.2))
  have flag : rankPrefixFlag h R j i (prefixSet ∅ before) z = true := by
    simp [rankPrefixFlag,nontrivial,prior,changed,pair]
  apply prefixFlag_true_of_member h _ _ z _ ?_ flag
  rw [split]
  exact orderedPrefixFlags_contains h R j ∅ before i after

variable (physical : Physical S) (P : Placement C D X)
  {A B G : h.J → Type}
  [∀ z,Fintype (A z)] [∀ z,DecidableEq (A z)] [∀ z,Nonempty (A z)]
  [∀ z,Fintype (B z)] [∀ z,DecidableEq (B z)] [∀ z,Nonempty (B z)]
  [∀ z,Fintype (G z)] [∀ z,AddCommGroup (G z)]
  (U : ∀ z,Matrix X (A z × B z) ℂ) (T : ∀ z,Projective (A z) (G z))

include physical in
/-- The common physical RPR inputs, together with their branchwise
scalar/complete center identities, supply the actual stages of the
ordered packet fold. -/
theorem controls_ordered_packet_prefix (R : h.J → Ranks I) (j : I)
    (s : Finset I) (xs : List I) (isometry : ∀ z,(U z)ᴴ * U z = 1)
    (M : Finset I → I → h.J → Op (HH (X := X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (shape : ∀ s i z,
      center (M s i z) (positive s i z) =
        branchChoice h (packetScalar h U T) (packetComplete h U T)
          (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P)) (packetScalar h U T)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (packetScalar h U T) (packetComplete h U T)
        (prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs))) := by
  apply controls_packet_prefix physical h P U T isometry (fun _ => false)
    (orderedPrefixFlags h R j s xs)
  · change h.Controls _ (packetScalar h U T)
    exact start
  · refine orderedPrefixFlags_available h R j s xs
      (P := fun flag => h.Controls (Physical.matrices (Physical.matrices P))
        (branchChoice h (packetScalar h U T) (packetComplete h U T) flag)) ?_
    intro t i
    have gate := History.controls_uniform_center_on_matrix physical h P (M t i)
      (positive t i) (available t i)
    have eq : (fun z => center (M t i z) (positive t i z)) =
        branchChoice h (packetScalar h U T) (packetComplete h U T)
          (rankPrefixFlag h R j i t) := funext (shape t i)
    rw [eq] at gate
    exact gate

end Holant.Pauli.UniformCenter
