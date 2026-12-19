import Holant.MachineCycleGuide
import Holant.MachineRouteProgram
import Holant.MachineNumbering

/-!
# Polynomial-time access to the representative walk

The state tape holds one edge end and one block number. Every
iteration either updates this fixed record or returns no successor.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Encoding

abbrev endCode {n : ℕ} : End n → Word := Tape.pair Tape.number Tape.bit
abbrev stationCode {n b : ℕ} : Station n b → Word := Tape.pair endCode Tape.number
abbrev ticketCode {n b : ℕ} : Ticket n b → Word :=
  Tape.pair Tape.number (Tape.pair Tape.number Tape.number)

theorem end_unique {n : ℕ} : Function.Injective (endCode (n := n)) := by
  intro a b h
  obtain ⟨p,q⟩ := push_eq.mp h
  exact Prod.ext (Tape.number_unique p) (List.cons.inj q).1

theorem station_bound {n b : ℕ} (s : Option (Station n b)) :
    (Tape.opt stationCode s).length ≤ fieldSize (fieldSize n 1) b + 1 := by
  cases s with
  | none => exact Nat.zero_le _
  | some s =>
    simp only [Tape.opt,stationCode,endCode,Tape.pair,push_length,Tape.number,Tape.bit,
      unary,List.length_cons,List.length_nil,List.length_replicate,fieldSize]
    omega

variable {X Y : Type} {enc : X → Word} {src : Y → Word} {n : X → ℕ} {b : ℕ}
structure Guided (enc : X → Word) {n : X → ℕ} (G : ∀ x, Guide (n x) b) : Prop where
  length : Counts enc n
  go : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (s : ∀ y, Station (n (r y)) b),
    Computes src (fun y => enc (r y)) → Tape src (fun _ => stationCode) s →
    Tape src (fun _ => Tape.opt stationCode) (fun y => (G (r y)).go (s y))

namespace Guided
variable {G : ∀ x, Guide (n x) b} {s : ∀ x, Station (n x) b} {k : X → ℕ}
variable {t : ∀ x, Ticket (n x) b}

theorem origin (ht : Tape enc (fun _ => ticketCode) t) :
    Tape enc (fun _ => stationCode) (fun x => Guide.origin (t x)) :=
  (ht.fst.of_pair (Tape.of_bool (.const _ false))).of_pair ht.snd.fst

variable (g : Guided enc G)
include g

theorem read (r : Y → X) (hr : Computes src (fun y => enc (r y))) :
    Guided src (fun y => G (r y)) where
  length := g.length.read r hr
  go a v ha := g.go (r ∘ a) v (hr.read _ ha)

theorem visit (hs : Tape enc (fun _ => stationCode) s) (hk : Counts enc k) :
    Tape enc (fun _ => Tape.opt stationCode) (fun x => (G x).visit (s x) (k x)) := by
  refine Tape.scan (fun x => (G x).visit (s x)) hk hs.some ?_
    (((g.length.size.field (.const _ 1)).field (.const _ b)).add (.const _ 1))
    (fun _ _ _ => station_bound _)
  intro Y code r j _ hr _ hv
  exact (hv.bindOption (f := fun y => (G (r y)).go)
    (fun a v ha hu => g.go (r ∘ a) v (hr.read _ ha) hu)).cong
      (fun _ => (Guide.visit_succ _ _ _).symm)

theorem place (ht : Tape enc (fun _ => ticketCode) t) (hk : Counts enc k) :
    Tape enc (fun _ => endCode) (fun x => (G x).place (t x) (k x)) :=
  ((g.visit (origin ht) hk).getD (origin ht)).fst

theorem closes (ht : Tape enc (fun _ => ticketCode) t) :
    Tests enc (fun x => ((G x).visit (Guide.origin (t x)) ((t x).2.2.val+1)).map Prod.fst =
      some ((t x).1,false)) := by
  have h := g.visit (origin ht) (ht.snd.snd.finite.add (.const _ 1))
  have u := h.mapOption (f := fun _ => Prod.fst) (b := fun _ => endCode)
    (fun _ _ _ h => h.fst)
  exact u.eq ((origin ht).fst.some) (fun _ => Routing.opt_inj end_unique)

theorem proper (ht : Tape enc (fun _ => ticketCode) t) :
    Tests enc (fun x => ((G x).proposal (t x)).Proper) := by
  have a := Tape.range (ht.snd.snd.finite.add (.const _ 1))
  have r := a.forall_mem (f := fun x i =>
      i.val = 0 ∨ (t x).1.val < ((G x).place (t x) i.val).1.val)
    (fun s _ hs hi => (hi.finite.eq (.const _ 0)).or
      ((ht.read s hs).fst.finite.lt ((g.read s hs).place (ht.read s hs) hi.finite).fst.finite))
  apply r.iff
  intro x
  constructor
  · intro z
    refine ⟨rfl,fun i e => ?_⟩
    exact (z i (List.mem_finRange i)).resolve_left (fun h => e (Fin.ext h))
  · intro z i _
    by_cases u : i.val = 0
    · exact Or.inl u
    · exact Or.inr (z.2 i (fun v => u (congrArg Fin.val v)))

theorem good (ht : Tape enc (fun _ => ticketCode) t) :
    Tests enc (fun x => (G x).Good (t x)) :=
  (g.closes ht).and (g.proper ht)

end Guided
end Holant.Oracle.Tour
