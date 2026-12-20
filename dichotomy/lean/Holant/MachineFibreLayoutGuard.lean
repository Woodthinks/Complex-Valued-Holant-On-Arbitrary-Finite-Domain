import Holant.MachineFibrePhysicalAccess

/-! A dead choice uses a readable empty layout. The active branch keeps
the exact physical layout, including its original wire and slot names. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {D : Type} (s : Data D) (a : ℕ)

def empty : PhysicalLayout s a where
  retained := fun _ => False
  pure := fun _ => False
  disjoint _ h := h.elim
  degree := fun _ => 0
  retained_pos _ h := h.elim
  join := id
  twice _ := rfl
  distinct _ h := h.elim
  partner _ h := h.elim
  site _ h := h.elim

variable {X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {n : ℕ} (active : X → Prop)
  (actual : ∀ x : {x // active x},PhysicalLayout (S x.val) n)

def guarded (x : X) : PhysicalLayout (S x) n :=
  if h : active x then actual ⟨x,h⟩ else empty (S x) n

omit [Fintype D] in
theorem guarded_active (x : X) (h : active x) : guarded active actual x = actual ⟨x,h⟩ := by
  simp [guarded,h]

omit [Fintype D] in
theorem guarded_dead (x : X) (h : ¬active x) : guarded active actual x = empty (S x) n := by
  simp [guarded,h]

theorem reads_guarded (input : InputData enc S) (test : Tests enc active)
    (read : Reads (fun x : {x // active x} => enc x.val) actual) :
    Reads enc (guarded active actual) where
  input := input
  retained r i hr hi := by
    have choice := test.read r hr
    apply Known.cases (fun y => active (r y)) choice
    · let r' (y : {y // active (r y)}) : {x // active x} := ⟨r y.val,y.property⟩
      have h := read.retained r' (fun y => i y.val) (hr.read Subtype.val (.identity _))
        (hi.read Subtype.val (.identity _))
      exact h.iff fun y => by simp [guarded,y.property,r']
    · exact (Known.const _ False).iff fun y => by simp [guarded,empty,y.property]
  pure r i hr hi := by
    have choice := test.read r hr
    apply Known.cases (fun y => active (r y)) choice
    · let r' (y : {y // active (r y)}) : {x // active x} := ⟨r y.val,y.property⟩
      have h := read.pure r' (fun y => i y.val) (hr.read Subtype.val (.identity _))
        (hi.read Subtype.val (.identity _))
      exact h.iff fun y => by simp [guarded,y.property,r']
    · exact (Known.const _ False).iff fun y => by simp [guarded,empty,y.property]
  degree r i hr hi := by
    apply Builds.cases (fun y => active (r y)) (test.read r hr)
    · let r' (y : {y // active (r y)}) : {x // active x} := ⟨r y.val,y.property⟩
      exact (read.degree r' (fun y => i y.val) (hr.read Subtype.val (.identity _))
        (hi.read Subtype.val (.identity _))).cong (fun y => by simp [guarded,y.property,r'])
    · exact (Unary.const _ 0).cong (fun y => by simp [guarded,empty,y.property])
  join r s hr hs := by
    apply Tape.cases (fun y => active (r y)) (test.read r hr)
    · let r' (y : {y // active (r y)}) : {x // active x} := ⟨r y.val,y.property⟩
      exact (read.join r' (fun y => s y.val) (hr.read Subtype.val (.identity _))
        (hs.read Subtype.val (.identity _))).cong (fun y => by simp [guarded,y.property,r'])
    · exact (hs.read Subtype.val (.identity _)).cong (fun y => by simp [guarded,empty,y.property])

end Holant.Channel.Filtration.Data.PhysicalLayout
