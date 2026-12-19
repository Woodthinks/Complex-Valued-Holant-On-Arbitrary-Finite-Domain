import Holant.MachineScanPriority

/-! Enumerate every numbered incidence, then use the same fixed padded
slot and mask names at each incidence. Label and cut addresses are kept
in separate lists so a cut lookup never runs before label saturation. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Transfer.Page
open Encoding
open scoped Classical

abbrev CutAddress (b d : ℕ) := Fin d × Finset (Fin b × Fin d)

private def ordered (A : Type) [Fintype A] : List A :=
  List.ofFn (Fintype.equivFin A).symm

variable {X : Type} {J : X → Type} {enc : X → Word} (p : Index J) (b d : ℕ)

def cutName (b d : ℕ) (c : CutAddress b d) : Word := unary (Fintype.equivFin (CutAddress b d) c).val

def addressName (x : X) (a : J x × Option (CutAddress b d)) : Word :=
  push (unary (p.slot x a.1).val) (Tape.opt (cutName b d) a.2)

def ports (x : X) : List (J x) := List.ofFn (p.slot x).symm

def labelAddresses (x : X) : List (J x × Option (CutAddress b d)) :=
  (ports p x).map fun i => (i,none)

def cutAddresses (x : X) : List (J x × Option (CutAddress b d)) :=
  (ports p x).flatMap fun i => (ordered (CutAddress b d)).map fun k => (i,some k)

theorem ports_tape (hp : p.Clock false (fun _ => True) enc) :
    Tape enc (fun x => Tape.array (fun i => unary (p.slot x i).val)) (ports p) := by
  refine (Tape.range hp).cast (fun x => ?_)
  simp only [Tape.array,ports,List.finRange,List.length_ofFn,List.map_ofFn,Function.comp_def,Tape.number,
    Equiv.apply_symm_apply]

theorem label_addresses_tape (hp : p.Clock false (fun _ => True) enc) :
    Tape enc (fun x => Tape.array (addressName p b d x)) (labelAddresses p b d) := by
  apply (ports_tape p hp).map
  intro Y code a i ha hi
  exact hi.build.field (.const _ [])

theorem cut_addresses_tape (hp : p.Clock false (fun _ => True) enc) :
    Tape enc (fun x => Tape.array (addressName p b d x)) (cutAddresses p b d) := by
  apply (ports_tape p hp).flatMap
  intro Y code a i ha hi
  have list : Tape code (fun _ => Tape.array (cutName b d)) (fun _ => ordered (CutAddress b d)) :=
    .const _ _
  apply list.map
  intro Z src r k hr hk
  exact (hi.read r hr).build.field hk.some.build

theorem all_label_addresses (x : X) (i : J x) : (i, none) ∈ labelAddresses p b d x := by
  apply List.mem_map.mpr
  exact ⟨i,List.mem_ofFn.mpr ⟨p.slot x i,(p.slot x).symm_apply_apply i⟩,rfl⟩

theorem all_cut_addresses (x : X) (i : J x) (c : CutAddress b d) :
    (i, some c) ∈ cutAddresses p b d x := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_ofFn.mpr ⟨p.slot x i,(p.slot x).symm_apply_apply i⟩,List.mem_map.mpr ?_⟩
  exact ⟨c,List.mem_ofFn.mpr ⟨Fintype.equivFin _ c,(Fintype.equivFin _).symm_apply_apply c⟩,rfl⟩

end Holant.Oracle.Chart.Transfer.Page
