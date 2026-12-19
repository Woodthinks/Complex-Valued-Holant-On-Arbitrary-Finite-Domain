import Holant.ClassicalRouteFaithful

/-!
# Bidirectional transport of all prefix alphabets

Finite lists of corresponding one-visit maps induce equivalences
at every prefix. The initial and successor tests commute with these
equivalences. A test may fail because a visit is absent or because
endpoint labels disagree. Both cases are preserved.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition

variable {α D X Y O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)} [CommRing O] [Field K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  {φ : O →+* ℂ} {ρ : O →+* K}

namespace Passage

variable (L : Passage S φ ρ A B)

def initial : Key b d ℂ → Key b d K → Prop :=
  Transferred (L.comparison.reads (L.frame 0) (L.frame 0))

structure Local : Prop where
  source : ∀ v ∈ B.initial, ∃ u ∈ A.initial, L.initial u v
  target : ∀ u ∈ A.initial, ∃ v ∈ B.initial, L.initial u v
  first : ∀ i y, y ∈ B.options i → ∃ x ∈ A.options i, L.localRel i x y
  second : ∀ i x, x ∈ A.options i → ∃ y ∈ B.options i, L.localRel i x y

variable {L}

omit [DecidableEq D] [Nonempty D] in
theorem Local.forward (m : L.Local) : Descent L.rel A B where
  labels h := ⟨h.2.2.1,h.2.2.2.1⟩
  functional h g := L.functional h g
  initial v hv := by
    obtain ⟨u,hu,e⟩ := m.source _ hv
    exact ⟨u,hu,.start hu,.start hv,e⟩
  next i _ _ h y hy e := by
    obtain ⟨x,hx,g⟩ := m.first i y hy
    have he := h.2.2.2.1.trans (e.trans g.1.symm)
    exact ⟨x,hx,he,L.append h hx hy g he⟩

theorem Local.reverse (m : L.Local) (H : Physical S) :
    Descent (fun i v u => L.rel i u v) B A where
  labels h := ⟨h.2.2.1.symm,h.2.2.2.1.symm⟩
  functional h g := L.reflects H h g
  initial u hu := by
    obtain ⟨v,hv,e⟩ := m.target _ hu
    exact ⟨v,hv,.start hu,.start hv,e⟩
  next i _ _ h x hx e := by
    obtain ⟨y,hy,g⟩ := m.second i x hx
    have he := h.2.2.2.1.symm.trans (e.trans g.1)
    exact ⟨y,hy,he,L.append h hx hy g e⟩

omit [DecidableEq D] [Nonempty D] in
theorem action {i : Fin (n+1)} {u v} (h : L.rel i.castSucc u v)
    {x y} (hx : A.schedule.available x) (hy : B.schedule.available y)
    (k : Option.Rel (L.localRel i) (A.action i x) (B.action i y)) :
    Option.Rel (L.rel i.succ)
      ((A.action i x).bind (attach u)) ((B.action i y).bind (attach v)) := by
  generalize ea : A.action i x = a at k ⊢
  generalize eb : B.action i y = b' at k ⊢
  cases k with
  | none => exact .none
  | @some s t g =>
    have he : u.2.1 = s.1 ↔ v.2.1 = t.1 := by rw [h.2.2.2.1,g.1]
    simp only [Option.bind_some,attach]
    by_cases hs : u.2.1 = s.1
    · rw [ite_eq_left hs,ite_eq_left (he.mp hs)]
      exact .some (L.append h (hx.2 i _ ea) (hy.2 i _ eb) g hs)
    rw [ite_eq_right hs,ite_eq_right (mt he.mpr hs)]
    exact .none

omit [DecidableEq D] [Nonempty D] in
theorem enter {x y} (hx : A.schedule.available x) (hy : B.schedule.available y)
    (k : Option.Rel L.initial (A.enter x) (B.enter y)) :
    Option.Rel (L.rel 0) (A.enter x) (B.enter y) := by
  generalize ea : A.enter x = a at k ⊢
  generalize eb : B.enter y = b' at k ⊢
  cases k with
  | none => exact .none
  | some g => exact .some ⟨.start (hx.1 _ ea),.start (hy.1 _ eb),g⟩

variable [DecidableEq K] (H : Physical S) (m : L.Local)

def Local.labels (m : L.Local) (H : Physical S) (i : Fin (n+2)) :=
  m.forward.link (m.reverse H) i

theorem Local.start (m : L.Local) (H : Physical S) {x y}
    (hx : A.schedule.available x) (hy : B.schedule.available y)
    (k : Option.Rel L.initial (A.enter x) (B.enter y)) (j : A.schedule.Label 0) :
    A.schedule.run.test.start x j =
      B.schedule.run.test.start y (m.labels H 0 j) :=
  m.forward.start (m.reverse H) (enter hx hy k) j

theorem Local.next (m : L.Local) (H : Physical S) {x y}
    (hx : A.schedule.available x) (hy : B.schedule.available y)
    (i : Fin (n+1)) (k : Option.Rel (L.localRel i) (A.action i x) (B.action i y))
    (j : A.schedule.Label i.castSucc) (t : A.schedule.Label i.succ) :
    A.schedule.run.test.transition i x j t =
      B.schedule.run.test.transition i y (m.labels H i.castSucc j) (m.labels H i.succ t) :=
  m.forward.next_step (m.reverse H) i j t (fun _ _ h => action h hx hy k)

end Passage

end Route

end Holant.Pauli

