import Holant.ListFunction

/-! Filtered lists and access by a distinguishing test. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open Encoding
open scoped Classical
variable {A : Type}

def subset (a : Book A) (p : A → Prop) : Book {i // p i} where
  name t := a.name t.val
  inj := fun _ _ e => Subtype.ext (a.inj e)
  entries := (a.entries.filter (fun i => decide (p i))).attachWith p
    (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  nodup := by
    apply (List.nodup_map_iff (f := fun t : {i // p i} => id t.val)
      (fun _ _ h => Subtype.ext h)).mp
    rw [List.attachWith_map_val,List.map_id_fun]
    exact a.nodup.filter _
  complete t := (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨a.complete _,decide_eq_true t.property⟩)

variable {X : Type} {enc : X → Word} {U : X → Type} {a : ∀ x, Book (U x)} {p : ∀ x, U x → Prop}

theorem list_subset (h : Listable enc a)
    (hp : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      Tests code (fun y => p (r y) (i y))) :
    Listable enc (fun x => subset (a x) (p x)) := by
  have k := h.filter (f := fun x i => decide (p x i)) (fun r i hr hi =>
    (hp r i hr hi).map fun q => decide q)
  apply k.build.congr
  intro x
  simp only [subset,Tape.array,List.length_attachWith,List.attachWith_map_val]

theorem known [Fintype A] [Nonempty A] {t : X → A} (h : Read enc (fun _ => fixed A) t) :
    Tests enc t := Known.finite fun i => Book.eq h (Builds.const _ ((fixed A).name i))

theorem fixed_read [Fintype A] {t : X → A} (h : Tests enc t) : Read enc (fun _ => fixed A) t :=
  h.output (fixed A).name

theorem determine (h : Listable enc a) {t : ∀ x, U x}
    (ht : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      Tests code (fun y => i y = t (r y))) : Read enc a t := by
  let e : Index U := ⟨fun x => (a x).entries.length,fun x => (a x).order⟩
  have he : e.Item false (fun _ => True) enc t := by
    apply e.determine h.count
    exact ht Sigma.fst (fun y => y.2) e.origin
      ((at_slot (h.read Sigma.fst e.origin) (fun y => e.slot y.1 y.2) e.element).cong
        (fun _ => Equiv.symm_apply_apply _ _))
  exact (at_slot h _ he).cong (fun _ => Equiv.symm_apply_apply _ _)

end Holant.Oracle.Book
