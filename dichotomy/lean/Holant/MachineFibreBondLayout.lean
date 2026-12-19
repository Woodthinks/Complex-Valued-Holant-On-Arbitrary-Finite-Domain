import Holant.MachineFibrePhysicalAccess

/-! A tested pure bond determines both local mates. Active slots without
a bond remain registered, and padded slots have no fibre coordinates. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {D : Type} {d : Data D} {a : ℕ}

structure BondLayout (d : Data D) (a : ℕ) where
  bond : FormalEnd d a → FormalEnd d a → Prop
  degree : Fin (d.formalSize a) → ℕ
  proper : ∀ s t,bond s t → s ≠ t
  symm : ∀ s t,bond s t → bond t s
  unique : ∀ s t u,bond s t → bond s u → t = u
  sameSite : ∀ s t,bond s t → d.formalOwner s = d.formalOwner t
  opposite : ∀ i, (∃ t,bond (i,false) t) ↔ (∃ t,bond (i,true) t)

namespace BondLayout

variable (A : BondLayout d a)

def HasMate (s : FormalEnd d a) : Prop := ∃ t,A.bond s t

def mate (s : FormalEnd d a) : FormalEnd d a := if h : A.HasMate s then h.choose else s

theorem mate_bond {s : FormalEnd d a} (h : A.HasMate s) : A.bond s (A.mate s) := by
  rw [mate,dite_eq_left h]
  exact h.choose_spec

theorem mate_eq_of_bond {s t : FormalEnd d a} (h : A.bond s t) : A.mate s = t :=
  A.unique _ _ _ (A.mate_bond ⟨t,h⟩) h

theorem mate_eq_iff (s t : FormalEnd d a) : t = A.mate s ↔ A.bond s t ∨ ¬A.HasMate s ∧ t = s := by
  by_cases h : A.HasMate s
  · constructor
    · rintro rfl
      exact Or.inl (A.mate_bond h)
    · rintro (bond|⟨no,_⟩)
      · exact (A.mate_eq_of_bond bond).symm
      · exact (no h).elim
  · have none : ¬A.bond s t := fun b => h ⟨t,b⟩
    simp [mate,h,none]

theorem mate_twice (s : FormalEnd d a) : A.mate (A.mate s) = s := by
  by_cases h : A.HasMate s
  · exact A.mate_eq_of_bond (A.symm _ _ (A.mate_bond h))
  · simp [mate,h]

def IsPure (i : Fin (d.formalSize a)) : Prop := A.HasMate (i,false)

theorem pure_mate (s : FormalEnd d a) : A.IsPure s.1 ↔ A.HasMate s := by
  obtain ⟨i,b⟩ := s
  cases b
  · rfl
  · exact A.opposite i

def IsRetained (i : Fin (d.formalSize a)) : Prop := 0 < A.degree i ∧ ¬A.IsPure i

def layout : PhysicalLayout d a where
  retained := A.IsRetained
  pure := A.IsPure
  disjoint _ h := h.2
  degree := A.degree
  retained_pos _ h := h.1
  join := A.mate
  twice := A.mate_twice
  distinct s h := (A.proper _ _ (A.mate_bond ((A.pure_mate s).mp h))).symm
  partner s h := (A.pure_mate (A.mate s)).mpr ⟨s,A.symm _ _ (A.mate_bond ((A.pure_mate s).mp h))⟩
  site s h := (A.sameSite _ _ (A.mate_bond ((A.pure_mate s).mp h))).symm

variable [Fintype D] {X : Type} {enc : X → Word} {S : X → Data D} {F : ∀ x,BondLayout (S x) a}

structure Reads (enc : X → Word) (F : ∀ x,BondLayout (S x) a) : Prop where
  input : InputData enc S
  bond : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s t : ∀ y,FormalEnd (S (r y)) a),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) s →
    Tape code (fun _ => endCode) t → Tests code (fun y => (F (r y)).bond (s y) (t y))
  degree : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin ((S (r y)).formalSize a)),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (F (r y)).degree (i y))

namespace Reads

variable (h : Reads enc F) {Y : Type} {code : Y → Word} (r : Y → X)
  (hr : Computes code (fun y => enc (r y)))

include h hr
theorem hasMate (s : ∀ y,FormalEnd (S (r y)) a) (hs : Tape code (fun _ => endCode) s) :
    Tests code (fun y => (F (r y)).HasMate (s y)) :=
  Book.any (list_ends ((h.input.read r hr).formal_size a)) (fun t z ht hz =>
    h.bond (r ∘ t) (fun y => s (t y)) z (hr.read t ht) (hs.read t ht) hz)

theorem readMate (s : ∀ y,FormalEnd (S (r y)) a) (hs : Tape code (fun _ => endCode) s) :
    Tape code (fun _ => endCode) (fun y => (F (r y)).mate (s y)) := by
  apply Book.determine (list_ends ((h.input.read r hr).formal_size a))
  intro Z src t z ht hz
  have same := Book.eq hz (hs.read t ht)
  have exit := (h.hasMate r hr s hs).read t ht
  have test := (h.bond (r ∘ t) (fun y => s (t y)) z (hr.read t ht) (hs.read t ht) hz).or (exit.not.and same)
  exact test.iff (fun y => ((F (r (t y))).mate_eq_iff (s (t y)) (z y)).symm)

theorem readPure (i : ∀ y,Fin ((S (r y)).formalSize a)) (hi : Counts code (fun y => (i y).val)) :
    Tests code (fun y => (F (r y)).IsPure (i y)) := by
  have n : Tape code (fun _ => Tape.number) i := hi
  exact h.hasMate r hr (fun y => (i y,false)) (n.of_pair (Tape.of_bool (.const _ false)))

theorem readRetained (i : ∀ y,Fin ((S (r y)).formalSize a)) (hi : Counts code (fun y => (i y).val)) :
    Tests code (fun y => (F (r y)).IsRetained (i y)) :=
  ((Unary.const _ 0).lt (h.degree r i hr hi)).and (h.readPure r hr i hi).not

omit hr in
theorem physical : PhysicalLayout.Reads enc (fun x => (F x).layout) where
  input := h.input
  retained r i hr hi := h.readRetained r hr i hi
  pure r i hr hi := h.readPure r hr i hi
  degree := h.degree
  join r s hr hs := h.readMate r hr s hs

end Reads
end BondLayout
end Holant.Channel.Filtration.Data
