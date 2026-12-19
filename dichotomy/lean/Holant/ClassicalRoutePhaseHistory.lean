import Holant.ClassicalRoutePhasePath
import Holant.ClassicalRouteReverseCoefficients

/-! Corrected and original walks have the same sequence of original
slot positions. At each visit the two endpoint phase matrices and the
scalar relating the actual coefficients are recorded. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x y z : W.Point}

abbrev pointPhase (A : W.Diagonal r) (t : ∀ v, Directions (r.localDirections v)) (x : W.Point) : Op (SpaceAt x) :=
  angleGate (coordinates A x) (Slot.Toral.axis ((A x.1).label x.2.1) x.2.2 (r.angles (t x.1.1) x.1.2))

def peerMatrix (x : W.Point) : Matrix (SpaceAt x) (SpaceAt (W.peer x)) ℂ := (to_peer x).choose

omit [DecidableEq D] in
theorem peerMatrix_wire (x : W.Point) : W.Wire x (W.peer x) (peerMatrix x) := (to_peer x).choose_spec

def exitPhase (A : W.Diagonal r) (t : ∀ v, Directions (r.localDirections v)) (x : W.Point) : Op (SpaceAt x) :=
  peerMatrix x * (pointPhase A t (W.peer x))ᵀ * (peerMatrix x)ᵀ

omit [DecidableEq D] in
theorem exitPhase_wire (A : W.Diagonal r) (t : ∀ v, Directions (r.localDirections v))
    {T : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : W.Wire x y T) :
    exitPhase A t x = T * (pointPhase A t y)ᵀ * Tᵀ := by
  have he := g.end_eq
  subst y
  unfold exitPhase
  rw [(peerMatrix_wire x).same_map g]

theorem Leap.phase_relation (A : W.Diagonal r) (H : Pauli.Physical S)
    (w t : ∀ v, Directions (r.localDirections v)) (hf : W.Flat (filteredAt r w))
    {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : W.Leap (r.updated w t) x y M) :
    ∃ T, W.Leap (filteredAt r w) x y T ∧ ∃ c : ℂ,c ≠ 0 ∧
      M = c • (pointPhase A t x * T * exitPhase A t y) := by
  cases g with
  | pair v a c h i j hb Q u =>
    obtain ⟨T,hT,d,hd,hE⟩ := pairedWire_unphase A H w t hf a h hb Q u
    refine ⟨T,hT,d,hd,?_⟩
    rw [exitPhase_wire A t u.reverse,Matrix.transpose_transpose]
    exact hE

inductive PhaseHistory (W : N.Selection) (f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ)
    (P Q : ∀ x : W.Point, Op (SpaceAt x)) :
    ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) ℂ → Matrix (SpaceAt x) (SpaceAt y) ℂ → ℕ → Prop where
  | start (x : W.Point) : PhaseHistory W f g P Q x x 1 1 0
  | next {x y z : W.Point} {M T : Matrix (SpaceAt x) (SpaceAt y) ℂ}
      {A B : Matrix (SpaceAt y) (SpaceAt z) ℂ} {n : ℕ} {c : ℂ}
      (path : PhaseHistory W f g P Q x y M T n)
      (old : W.Leap f y z A) (new : W.Leap g y z B) (hc : c ≠ 0) (eq : B = c • (P y * A * Q z)) :
      PhaseHistory W f g P Q x z (M*A) (T*B) (n+1)

theorem CountedTravel.phase_history (A : W.Diagonal r) (H : Pauli.Physical S)
    (w t : ∀ v, Directions (r.localDirections v)) (hf : W.Flat (filteredAt r w))
    {n : ℕ} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} (g : CountedTravel W (r.updated w t) x y M n) :
    ∃ T, PhaseHistory W (filteredAt r w) (r.updated w t) (pointPhase A t) (exitPhase A t) x y T M n := by
  induction g with
  | start => exact ⟨1,.start _⟩
  | next _ h ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨M,hM,c,hc,he⟩ := h.phase_relation A H w t hf
    exact ⟨T*M,hT.next hM h hc he⟩

variable {P Q : ∀ x : W.Point, Op (SpaceAt x)}
  {M T : Matrix (SpaceAt x) (SpaceAt y) ℂ} {n : ℕ}

omit [DecidableEq D] in
theorem PhaseHistory.original (g : PhaseHistory W f g P Q x y M T n) : CountedTravel W f x y M n := by
  induction g with
  | start => exact .start _
  | next _ h _ _ _ ih => exact ih.next h

omit [DecidableEq D] in
theorem PhaseHistory.corrected (h : PhaseHistory W f g P Q x y M T n) : CountedTravel W g x y T n := by
  induction h with
  | start => exact .start _
  | next _ _ h _ _ ih => exact ih.next h

omit [DecidableEq D] in
theorem PhaseHistory.split_at {m : ℕ} (h : PhaseHistory W f g P Q x y M T (m+n)) :
    ∃ z U U' V V', PhaseHistory W f g P Q x z U U' m ∧ PhaseHistory W f g P Q z y V V' n ∧
      M = U*V ∧ T = U'*V' := by
  induction n generalizing y M T with
  | zero => exact ⟨y,M,T,1,1,h,.start y,(Matrix.mul_one _).symm,(Matrix.mul_one _).symm⟩
  | succ n ih =>
    cases h with
    | next h old new hc e =>
      obtain ⟨z,U,U',V,V',hU,hV,rfl,rfl⟩ := ih h
      exact ⟨z,U,U',_,_,hU,hV.next old new hc e,Matrix.mul_assoc _ _ _,Matrix.mul_assoc _ _ _⟩

end Holant.Pauli.Sites.Selection
