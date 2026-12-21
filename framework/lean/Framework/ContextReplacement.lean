import Framework.RadicalIdeal

/-! A context may contain any number of copies of the tensor being replaced. The observable quotient is exactly the equivalence relation tested by all closed contexts. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Framework.Observed
open Spaces

variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
variable (F : Alphabet D) (f g : Table D A)

inductive Context : {B : Type} → Table D B → Table D B → Prop where
  | hole : Context f g
  | given {B : Type} [Fintype B] [DecidableEq B] {x : Table D B} :
      x ∈ on F B → Context x x
  | scale {B : Type} {x y : Table D B} (c : ℂ) : Context x y → Context (c • x) (c • y)
  | add {B : Type} {x y u v : Table D B} :
      Context x y → Context u v → Context (x+u) (y+v)
  | change {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      {x y : Table D B} (e : B ≃ C) :
      Context x y → Context (fun z => x (z ∘ e)) (fun z => y (z ∘ e))
  | join {P B C : Type} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] {x y : Table D (P ⊕ B)} {u v : Table D (P ⊕ C)} :
      Context x y → Context u v → Context (pair x u) (pair y v)

theorem proper (u : f ∈ on F A) (v : g ∈ on F A) (k : Seen F f g)
    {B : Type} {x y : Table D B} (p : Context F f g x y) :
    x ∈ on F B ∧ y ∈ on F B ∧ ∀ [Fintype B] [DecidableEq B], Seen F x y := by
  induction p with
  | hole => exact ⟨u,v,by intros;convert k⟩
  | given h => exact ⟨h,h,fun _ _ => rfl⟩
  | scale c _ h => exact ⟨(on _ _).smul_mem _ h.1,(on _ _).smul_mem _ h.2.1,
      by intros;exact Seen.smul h.2.2 c⟩
  | add _ _ h i => exact ⟨(on _ _).add_mem h.1 i.1,(on _ _).add_mem h.2.1 i.2.1,
      by intros;exact Seen.add h.2.2 i.2.2⟩
  | change e _ h => exact ⟨change h.1 e,change h.2.1 e,by intros;exact Seen.relabel h.2.2 e⟩
  | join _ _ h i =>
    refine ⟨paired h.1 i.1,paired h.2.1 i.2.1,?_⟩
    intros
    convert Seen.parallel h.2.2 i.2.2 h.2.1 i.1

theorem universal (u v : on F A) :
    view F u=view F v ↔ ∀ x y : Table D Empty, Context F u.val v.val x y → x=y := by
  rw [eq_iff]
  refine ⟨fun h _ _ q => scalar (proper F _ _ u.property v.property h q).2.2,?_⟩
  intro p z k
  let e := (Equiv.sumEmpty A Empty).symm
  have h := p _ _ (Context.change (Equiv.sumEmpty Empty Empty)
    (Context.join (Context.change e Context.hole) (Context.change e (Context.given k))))
  exact congrFun h Empty.elim

end Holant.Framework.Observed
