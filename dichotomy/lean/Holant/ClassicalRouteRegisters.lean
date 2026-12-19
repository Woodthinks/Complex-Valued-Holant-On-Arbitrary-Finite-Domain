import Holant.ClassicalRouteLetters

/-!
# Finite menus for route prefixes

A visit has a physical control type and its concrete list of
nonzero choices. Choosing a physical tuple reads a control label.
An intermediate control may be discarded immediately after naming
the product on the two surviving endpoint spaces.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Display Transition

namespace Named

open Display
variable {α D A X I J K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
  [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  {E : I → Op A} {M : I → Map X X} {L : J → Map X X} {N : K → Map X X}
  {P : Placement α D A} {U V W : Placement α D X}

theorem extend (H : Physical S) (h : Code S P E) (hg : Available S P E W.dual V M)
    (k : Named S U V L) (f : I × J → Map X X)
    (e : ∀ p : I × J, f p = L p.2 * M p.1)
    (hn : ∀ p, Normalized (f p)) (hc : Covers f N) :
    Named S U W N ∧
      ((P.pair (records U V)).pair (records U W)).Allows S
        (Reader.controlled (Display.prod E (record L)) (record N) (initial f N)) := by
  have he : f = fun p : I × J => L p.2 * M p.1 := funext e
  subst f
  exact Named.next H h hg k (fun i j => hn (i,j)) hc

end Named



variable {α D X : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {b d : ℕ} {A : Schedule X b d ℂ}

structure Menu (S : Set (Gate G D)) (U V : Placement α D (Fin d))
    (l : List (Key b d ℂ)) (op : X → Option (Key b d ℂ)) where
  I : Type
  R : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [fr : Fintype R]
  [dr : DecidableEq R]
  P : Placement α D R
  E : I → Op R
  code : Code S P E
  key : I → Option (Key b d ℂ)
  exactList : ∀ k, k ∈ l ↔ ∃ i, key i = some k
  gate : Available S P E V.dual U (fun i => read (key i))
  take : X → I
  eval : ∀ x, key (take x) = op x

attribute [instance] Menu.fi Menu.di Menu.fr Menu.dr

structure Menus (L : Lists S A) where
  start : Menu S (L.site 0) (L.site 0) A.initial A.enter
  visit : ∀ i, Menu S (L.site i.castSucc) (L.site i.succ) (A.options i) (A.action i)
  compatible : L.Compatible

namespace Menus

open Lists
variable {L : Lists S A} (M : Menus L)

def extended (i : Fin A.steps) (p : (M.visit i).I × A.Label i.castSucc) :=
  ((M.visit i).key p.1).bind (attach (A.key i.castSucc p.2))

omit [DecidableEq D] [Nonempty D] in
theorem extend_iff (i : Fin A.steps) (z : Key b d ℂ) :
    A.Reaches i.succ z ↔ ∃ p, M.extended i p = some z := by
  constructor
  · intro h
    have he : A.run.names i.succ =
        ((A.run.names i.castSucc).flatMap (fun u => (A.options i).filterMap (attach u))).dedup :=
      A.run.names_next i
    rw [A.reaches_iff,he,List.mem_dedup,List.mem_flatMap] at h
    obtain ⟨u,hu,hv⟩ := h
    obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp hv
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hu
    obtain ⟨k,hk⟩ := ((M.visit i).exactList v).mp hv
    have ht : A.key i.castSucc j = u := hj
    exact ⟨(k,j),by simp only [extended,hk,ht,Option.bind_some,e]⟩
  rintro ⟨⟨k,j⟩,h⟩
  obtain ⟨v,hv,e⟩ := Option.bind_eq_some_iff.mp h
  have h' := ((M.visit i).exactList v).mpr ⟨k,hv⟩
  unfold attach at e
  split at e
  next he =>
    rw [← Option.some.inj e]
    exact (A.reaches _ _).next h' he
  contradiction

omit [DecidableEq D] [Nonempty D] in
theorem extended_read (i : Fin A.steps) (p : (M.visit i).I × A.Label i.castSucc) :
    read (M.extended i p) = payload A i.castSucc p.2 * read ((M.visit i).key p.1) :=
  L.attach_read M.compatible i (A.reaches _ _) fun v hv =>
    ((M.visit i).exactList v).mpr ⟨_,hv⟩

omit [DecidableEq D] [Nonempty D] in
theorem start_iff (z : Key b d ℂ) :
    A.Reaches 0 z ↔ ∃ t, M.start.key t = some z := by
  rw [← M.start.exactList,A.reaches_iff]
  exact List.mem_dedup

theorem opening (H : Physical S) :
    Named S (L.site 0) (L.site 0) (payload A 0) ∧
    (M.start.P.pair (records (L.site 0) (L.site 0))).Allows S
      (Reader.controlled M.start.E (record (payload A 0))
        (initial (fun i => read (M.start.key i)) (payload A 0))) := by
  refine name H M.start.code M.start.gate ?_ (L.coverage M.compatible _ M.start_iff)
  exact fun i => L.read_normal _ fun z hz => (M.start_iff z).mpr ⟨i,hz⟩

theorem successor (H : Physical S) (i : Fin A.steps)
    (h : Named S (L.site 0) (L.site i.castSucc) (payload A i.castSucc)) :
    Named S (L.site 0) (L.site i.succ) (payload A i.succ) ∧
    (((M.visit i).P.pair (records (L.site 0) (L.site i.castSucc))).pair
      (records (L.site 0) (L.site i.succ))).Allows S
      (Reader.controlled (Display.prod (M.visit i).E (record (payload A i.castSucc)))
        (record (payload A i.succ))
        (initial (fun p => read (M.extended i p)) (payload A i.succ))) := by
  refine Named.extend (M := fun p => read ((M.visit i).key p))
    (L := payload A i.castSucc) (N := payload A i.succ)
    (U := L.site 0) (V := L.site i.castSucc) (W := L.site i.succ)
    H (M.visit i).code (M.visit i).gate h (fun p => read (M.extended i p))
    (M.extended_read i) ?_ (L.coverage M.compatible _ (M.extend_iff i))
  exact fun p => L.read_normal _ fun z hz => (M.extend_iff i z).mpr ⟨p,hz⟩

include M in
theorem prefixNamed (H : Physical S) (i : Fin (A.steps+1)) :
    Named S (L.site 0) (L.site i) (payload A i) := by
  induction i using Fin.induction with
  | zero => exact (M.opening H).1
  | succ j ih => exact (M.successor H j ih).1

end Menus

end Route

end Holant.Pauli

