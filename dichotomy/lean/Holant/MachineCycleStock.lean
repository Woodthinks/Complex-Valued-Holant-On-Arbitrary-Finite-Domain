import Holant.MachineCycleAligned
import Holant.MachinePairedValue
import Holant.MachineRoutePack

/-!
# Full list of route constraints

Candidate routes are generated from the wire name, starting block and
length. The list is polynomial even when there are exponentially many
physical assignments. Every listed direction was verified locally.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open scoped Classical
open Routing ClassicalSum.Cycle

namespace Guide
variable {n b : ℕ} (G : Guide n b)

def list (n b : ℕ) : List (Ticket n b) := (List.finRange n).flatMap fun i =>
  (List.finRange b).flatMap fun j => (List.finRange n).map fun k => (i,j,k)

def tickets := (list n b).filter (fun t => decide (G.Good t))
def routeAt (j : Fin G.tickets.length) := G.proposal (G.tickets.get j)

theorem all (t : Ticket n b) : t ∈ list n b :=
  List.mem_flatMap.mpr ⟨t.1,by simp,List.mem_flatMap.mpr
    ⟨t.2.1,by simp,List.mem_map.mpr ⟨t.2.2,by simp,rfl⟩⟩⟩

theorem good (j) : G.Good (G.tickets.get j) :=
  of_decide_eq_true (List.mem_filter.mp (List.get_mem G.tickets j)).2

theorem count : G.tickets.length ≤ n*(b*n) := by
  apply (List.length_filter_le _ _).trans
  simp [list,List.length_flatMap]

theorem complete {P : Pairing n} {R : Rule n b} {active : Station n b → Prop}
    (g : G.Representative R) (h : Predictable R active) (j)
    (a : Supported R active (P.track j)) : ∃ i, G.routeAt i = P.track j := by
  obtain ⟨t,p,e⟩ := G.cover g h a (P.track_proper j) (P.track_length j)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp
    (show t ∈ G.tickets from List.mem_filter.mpr ⟨all t,decide_eq_true p⟩)
  exact ⟨i,(congrArg G.proposal hi).trans e⟩

variable {X K : Type} [Field K] {d : ℕ}
variable (P : Pairing n) (M : End n → Matrix (Fin d) (Fin d) K)

def trace (p : Path n) := (List.ofFn (M ∘ p.position)).prod.trace

theorem trace_eq (j) :
    trace M (P.track j) = (walk P.cycleMap (M ∘ P.lead) j).value := rfl

def tests (T : Path n → Test X) : Batch X := ⟨G.tickets.length,T ∘ G.routeAt⟩

theorem all_pass {R : Rule n b} {active : Station n b → Prop}
    (g : G.Representative R) (h : Predictable R active)
    (T : Path n → Test X) (x : X)
    (live : ∀ j, Supported R active (P.track j) ∨ trace M (P.track j) ≠ 0)
    (valid : ∀ p, p.Proper → G.Permits p →
      ((T p).accepts x ↔ (p.Follows P → trace M p ≠ 0))) :
    (∀ w ∈ P.walks M, w.value ≠ 0) ↔ ∀ i, ((G.tests T).trial i).accepts x := by
  constructor
  · intro hw i
    refine (valid (G.routeAt i) (G.good i).2 (G.permits (G.good i))).mpr ?_
    intro e
    obtain ⟨j,hj⟩ := P.tracks (G.good i).2 e
    change G.routeAt i = P.track j at hj
    rw [hj,trace_eq]
    exact hw _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro t w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    rw [← trace_eq]
    rcases live j with a|a
    · obtain ⟨i,hi⟩ := G.complete g h j a
      have z : (T (G.routeAt i)).accepts x := t i
      have r := (valid (G.routeAt i) (G.good i).2 (G.permits (G.good i))).mp z
      rw [hi] at r
      exact r (P.track_follows j)
    · exact a

end Guide
end Holant.Oracle.Tour
