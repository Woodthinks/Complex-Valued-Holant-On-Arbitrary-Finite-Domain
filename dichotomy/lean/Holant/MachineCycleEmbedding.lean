import Holant.MachineCycleStock

/-! A fibre uses only its pure wires, whereas a guide names all the
formal wires of the instance. The two cycle lists agree on the pure
wires when these use their inherited order. Every unused formal wire
can be completed by pairing its two ends to one another. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Tour

open ClassicalSum.Cycle
open scoped Classical

variable {m n : ℕ} (e : Fin m ↪o Fin n)

def End.onWires (s : End m) : End n := (e s.1,s.2)

theorem End.onWires_injective : Function.Injective (End.onWires e) := fun _ _ h =>
  Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun s : End n => s.2) h)

theorem End.onWires_flip (s : End m) : End.onWires e (Pairing.flip s) =
    Pairing.flip (End.onWires e s) := rfl

theorem End.onWires_range (s : End n) : s ∈ Set.range (End.onWires e) ↔ s.1 ∈ Set.range e := by
  constructor
  · rintro ⟨t,rfl⟩
    exact Set.mem_range_self t.1
  rintro ⟨i,hi⟩
  exact ⟨(i,s.2),Prod.ext hi rfl⟩

namespace Pairing

variable (Q : Pairing m)

def extensionJoin (s : End n) : End n :=
  if h : s ∈ Set.range (End.onWires e) then End.onWires e (Q.join h.choose) else flip s

theorem extensionJoin_on (s : End m) :
    Q.extensionJoin e (End.onWires e s) = End.onWires e (Q.join s) := by
  have h : End.onWires e s ∈ Set.range (End.onWires e) := Set.mem_range_self s
  rw [extensionJoin, dite_eq_left h, End.onWires_injective e h.choose_spec]

theorem extensionJoin_off {s : End n} (h : s.1 ∉ Set.range e) : Q.extensionJoin e s = flip s :=
  dite_eq_right (mt (End.onWires_range e s).mp h)

def extend : Pairing n where
  join := Q.extensionJoin e
  twice s := by
    by_cases h : s ∈ Set.range (End.onWires e)
    · obtain ⟨t,rfl⟩ := h
      rw [Q.extensionJoin_on e, Q.extensionJoin_on e, Q.twice]
    have hf := mt (End.onWires_range e s).mpr h
    rw [Q.extensionJoin_off e hf, Q.extensionJoin_off e (s := flip s) hf, flip_flip]
  distinct s := by
    by_cases h : s ∈ Set.range (End.onWires e)
    · obtain ⟨t,rfl⟩ := h
      rw [Q.extensionJoin_on e]
      exact (End.onWires_injective e).ne (Q.distinct t)
    rw [Q.extensionJoin_off e (mt (End.onWires_range e s).mpr h)]
    exact flip_ne s

theorem extend_advance (s : End m) :
    (Q.extend e).advance (End.onWires e s) = End.onWires e (Q.advance s) := by
  change flip (Q.extensionJoin e (End.onWires e s)) = End.onWires e (flip (Q.join s))
  rw [Q.extensionJoin_on e, End.onWires_flip]

theorem extend_fixed (s : End n) (h : s.1 ∉ Set.range e) : (Q.extend e).advance s = s := by
  change flip (Q.extensionJoin e s) = s
  rw [Q.extensionJoin_off e h, flip_flip]

end Pairing

namespace Path

def onWires (p : Path m) : Path n := ⟨p.steps,End.onWires e ∘ p.position⟩

theorem onWires_proper (p : Path m) : (p.onWires e).Proper ↔ p.Proper := by
  constructor
  · intro h
    exact ⟨h.1,fun i hi => e.lt_iff_lt.mp (h.2 i hi)⟩
  · intro h
    exact ⟨h.1,fun i hi => e.strictMono (h.2 i hi)⟩

variable {P : Pairing n} {Q : Pairing m}

theorem onWires_follows (p : Path m)
    (compatible : ∀ s, P.advance (End.onWires e s) = End.onWires e (Q.advance s)) :
    (p.onWires e).Follows P ↔ p.Follows Q := by
  constructor
  · intro h i
    exact End.onWires_injective e ((compatible (p.position i)).symm.trans (h i))
  · intro h i
    exact (compatible (p.position i)).trans (congrArg (End.onWires e) (h i))

theorem project {p : Path n} (h : p.Follows P) (a : p.Proper)
    (compatible : ∀ s, P.advance (End.onWires e s) = End.onWires e (Q.advance s))
    (start : (p.position 0).1 ∈ Set.range e) :
    ∃ q : Path m, q.Proper ∧ q.Follows Q ∧ q.onWires e = p := by
  have exists_point (i : Fin (p.steps+1)) : p.position i ∈ Set.range (End.onWires e) := by
    induction i using Fin.induction with
    | zero => exact (End.onWires_range e _).mpr start
    | succ i ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨Q.advance s,?_⟩
      rw [← compatible,hs,h]
      exact congrArg p.position (finRotate_of_lt i.isLt)
  choose word hword using exists_point
  let q : Path m := ⟨p.steps,word⟩
  have eq : q.onWires e = p := congrArg (Path.mk p.steps) (funext hword)
  exact ⟨q,(q.onWires_proper e).mp (eq.symm ▸ a),(q.onWires_follows e compatible).mp (eq.symm ▸ h),eq⟩

theorem steps_of_fixed {p : Path n} (h : p.Follows P) (a : p.Proper)
    (hf : P.advance (p.position 0) = p.position 0) : p.steps = 0 := by
  obtain ⟨k,f⟩ := p
  cases k with
  | zero => rfl
  | succ k =>
    have eq : f (0 : Fin (k+2)) = f (Fin.succ 0) :=
      (hf.symm.trans (h 0)).trans (congrArg f (finRotate_of_lt (Nat.succ_pos k)))
    exact False.elim ((a.2 (Fin.succ 0) (by simp)).ne (congrArg Prod.fst eq))

theorem trace_of_zero_steps {L : Type} [Field L] {d : ℕ}
    {p : Path n} (M : End n → Matrix (Fin d) (Fin d) L) (h : p.steps = 0) :
    Guide.trace M p = (M (p.position 0)).trace := by
  obtain ⟨k,f⟩ := p
  change k = 0 at h
  subst k
  simp [Guide.trace]

end Path

namespace Pairing

variable {K L : Type} [Field K] [Field L] {d d' : ℕ} {Q : Pairing m} {P : Pairing n}
  {N : End m → Matrix (Fin d) (Fin d) K} {M : End n → Matrix (Fin d') (Fin d') L}

theorem walks_live_iff_tracks (Q : Pairing m) (N : End m → Matrix (Fin d) (Fin d) K) :
    (∀ z ∈ Q.walks N, z.value ≠ 0) ↔ ∀ j, Guide.trace N (Q.track j) ≠ 0 := by
  constructor
  · intro h j
    rw [Guide.trace_eq]
    exact h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro h z hm
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
    exact h j

theorem walks_live_of_embedding
    (compatible : ∀ s, P.advance (End.onWires e s) = End.onWires e (Q.advance s))
    (inactive : ∀ s, s.1 ∉ Set.range e → P.advance s = s ∧ (M s).trace ≠ 0)
    (trace : ∀ j, Guide.trace N (Q.track j) ≠ 0 ↔ Guide.trace M ((Q.track j).onWires e) ≠ 0) :
    (∀ z ∈ Q.walks N, z.value ≠ 0) ↔ ∀ z ∈ P.walks M, z.value ≠ 0 := by
  rw [walks_live_iff_tracks, walks_live_iff_tracks]
  constructor
  · intro h j
    let p := P.track j
    by_cases a : (p.position 0).1 ∈ Set.range e
    · obtain ⟨q,hq,hf,eq⟩ := Path.project e (P.track_follows j) (P.track_proper j) compatible a
      obtain ⟨i,rfl⟩ := Q.tracks hq hf
      rw [← eq]
      exact (trace i).mp (h i)
    obtain ⟨fixed,live⟩ := inactive (p.position 0) a
    have hs : p.steps = 0 := Path.steps_of_fixed (P.track_follows j) (P.track_proper j) fixed
    change Guide.trace M p ≠ 0
    rw [Path.trace_of_zero_steps M hs]
    exact live
  · intro h j
    have hp := ((Q.track j).onWires_proper e).mpr (Q.track_proper j)
    have hf := ((Q.track j).onWires_follows e compatible).mpr (Q.track_follows j)
    obtain ⟨i,eq⟩ := P.tracks hp hf
    exact (trace j).mpr (eq.symm ▸ h i)

end Pairing
end Holant.Oracle.Tour
