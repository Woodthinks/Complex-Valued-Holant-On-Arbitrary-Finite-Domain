import Holant.MachineTransitionEnumerate
import Holant.MachineCycleHistory

/-! A representative walk uses the first legal successor among the
finite list of oriented ends and block labels. Legality consults the
one-vertex transfer list, which is independent of the current physical
assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Oracle.Tour.Guide
open scoped Classical

variable {n b : ℕ}

def stations (n b : ℕ) : List (Station n b) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange b).map (fun k => ((i,false),k)) ++
      (List.finRange b).map (fun k => ((i,true),k))

theorem mem_stations (s : Station n b) : s ∈ stations n b := by
  obtain ⟨⟨i,a⟩,k⟩ := s
  refine List.mem_flatMap.mpr ⟨i,by simp,?_⟩
  cases a
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨k,by simp,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨k,by simp,rfl⟩)

def select (test : Station n b → Station n b → Bool) : Guide n b :=
  ⟨fun s => (stations n b).find? (test s)⟩

theorem select_representative (test : Station n b → Station n b → Bool) :
    (select test).Representative (fun s t => test s t = true) := by
  constructor
  · intro s t h
    exact List.find?_some h
  · rintro s ⟨t,ht⟩
    change ((stations n b).find? (test s)).isSome = true
    cases e : (stations n b).find? (test s) with
    | some z => rfl
    | none =>
      have hn := List.find?_eq_none.mp e t (mem_stations t)
      simp [ht] at hn

variable {X : Type} {enc : X → Word} {n₀ : X → ℕ}
  {test : ∀ x,Station (n₀ x) b → Station (n₀ x) b → Bool}

theorem stations_tape (h : Counts enc n₀) :
    Tape enc (fun _ => Tape.array stationCode) (fun x => stations (n₀ x) b) := by
  apply (Tape.range h).flatMap
  intro Y code r i _ hi
  have row (a : Bool) : Tape code (fun _ => Tape.array stationCode)
      (fun y => (List.finRange b).map fun k => ((i y,a),k)) := by
    apply (Tape.range (Unary.const code b)).map
    intro Z src q k hq hk
    exact ((hi.read q hq).of_pair (Tape.of_bool (.const _ a))).of_pair hk
  exact (row false).append (row true)

theorem select_guided (h : Counts enc n₀)
    (ht : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s t : ∀ y,Station (n₀ (r y)) b),
      Computes code (fun y => enc (r y)) → Tape code (fun _ => stationCode) s →
      Tape code (fun _ => stationCode) t → Tests code (fun y => test (r y) (s y) (t y))) :
    Guided enc (fun x => select (test x)) where
  length := h
  go r s hr hs := by
    apply (stations_tape (h.read r hr)).find
    intro Y code q t hq hT
    exact ht (r ∘ q) (fun y => s (q y)) t (hr.read q hq) (hs.read q hq) hT

end Holant.Oracle.Tour.Guide

namespace Holant.Oracle.Transfer
open Tour

namespace Local
variable {K X I : Type} {n b d : ℕ} (T : Local X I n b d K)

def successor (pure : End n → End n → Key b d K → Bool) (s t : Station n b) : Bool :=
  (T.options s.1 t.1).any fun z => decide (z.1 = s.2 ∧ z.2.1 = t.2) && pure s.1 t.1 z

theorem successor_iff (pure : End n → End n → Key b d K → Bool) (s t : Station n b) :
    T.successor pure s t = true ↔
      ∃ z ∈ T.options s.1 t.1,z.1 = s.2 ∧ z.2.1 = t.2 ∧ pure s.1 t.1 z = true := by
  simp only [successor,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

end Local

theorem VisitsAt.representative {K : Type} {S : Schema} {n b d : ℕ}
    (V : VisitsAt S n b d K) (base : Transitions.Row S.D) (hv : V.Reads)
    (pure : End n → End n → Key b d K → Bool) (R : Guide.Rule n b)
    (h : ∀ s t,R s t ↔ ∃ a z,V.step s.1 t.1 a = some z ∧
      z.1 = s.2 ∧ z.2.1 = t.2 ∧ pure s.1 t.1 z = true) :
    (Guide.select ((V.localTable base).successor pure)).Representative R := by
  have e (s t : Station n b) : (V.localTable base).successor pure s t = true ↔ R s t := by
    rw [Local.successor_iff,h]
    constructor
    · rintro ⟨z,hz,h₁,h₂,hp⟩
      obtain ⟨a,ha⟩ := (V.options_iff base hv s.1 t.1 z).mp hz
      exact ⟨a,z,ha,h₁,h₂,hp⟩
    · rintro ⟨a,z,ha,h₁,h₂,hp⟩
      exact ⟨z,(V.options_iff base hv s.1 t.1 z).mpr ⟨a,ha⟩,h₁,h₂,hp⟩
  have q := Guide.select_representative ((V.localTable base).successor pure)
  exact ⟨fun s t hst => (e s t).mp (q.1 s t hst),
    fun s ⟨t,hst⟩ => q.2 s ⟨t,(e s t).mpr hst⟩⟩

variable {Z : Type} {enc : Z → Word} {K X I : Z → Type} {n : Z → ℕ} {b d : ℕ}
  {x : ∀ z,X z → Word} {e : Index K} {T : ∀ z,Local (X z) (I z) (n z) b d (K z)}
  {pure : ∀ z,End (n z) → End (n z) → Key b d (K z) → Bool}

theorem Locally.guided (h : Locally enc x e T) (size : Counts enc n)
    (hpure : ∀ {Y : Type} {code : Y → Word} (r : Y → Z) (s t : ∀ y,End (n (r y)))
      (u : ∀ y,Key b d (K (r y))), Computes code (fun y => enc (r y)) →
      Tape code (fun _ => endCode) s → Tape code (fun _ => endCode) t →
      Keys code (e.pull r) u → Tests code (fun y => pure (r y) (s y) (t y) (u y))) :
    Guided enc (fun z => Guide.select ((T z).successor (pure z))) := by
  apply Guide.select_guided size
  intro Y code r s t hr hs ht
  apply (h.options r (fun y => (s y).1) (fun y => (t y).1) hr hs.fst ht.fst).any
  intro W src q u hq hu
  have hrq := hr.read q hq
  have hu' : Keys src (e.pull (r ∘ q)) u := hu
  have hsq := hs.read q hq
  have htq := ht.read q hq
  have tests := (hu'.fst.eq hsq.snd (fun _ => Tape.number_unique)).and
    (hu'.snd.fst.eq htq.snd (fun _ => Tape.number_unique))
  exact tests.decide.map₂ (hpure (r ∘ q) (fun y => (s (q y)).1) (fun y => (t (q y)).1)
    u hrq hsq.fst htq.fst hu') Bool.and

end Holant.Oracle.Transfer
