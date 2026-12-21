import Framework.SignLift
import Framework.OpenMap
import Framework.Connected

/-! One surviving term is precisely a state assignment together with a proper two-coloring. This description also handles isolated vertices and repeated endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Letters Realification

variable {I V E D R Q : Type} {r : I → ℕ} (G : Wiring r V E Empty)

abbrev Coloring (s : V → Bool) := Valid G (fun _ => .plain) s

def stamped (R : Type) (s : V → Bool) (x : Choice G (I := D)) :
    Choice G (I := Index D R) := fun i => code R (s i) (x i)

theorem end_sign (R : Type) (s : V → Bool) (x : Choice G (I := D)) (u : E) (b : Bool) :
    endAt G (stamped G R s x) u b=.inl (endAt G x u b,s (owner G (u,b))) := rfl

def assign (v : E → D) := Frames.pack G (v,Empty.elim)

theorem assignment_injective : Function.Injective (assign G (D := D)) :=
  fun _ _ t => congrArg Prod.fst (Frames.inject G t)

theorem closed (x : Choice G (I := D)) :
    (∀ u, endAt G x u false=endAt G x u true) ↔ x ∈ Set.range (assign G) := by
  constructor
  · intro t
    obtain ⟨⟨w,y⟩,rfl⟩ := Frames.consistent G x t
    exact ⟨w,by rw [Subsingleton.elim y (Empty.elim : Empty → D)];rfl⟩
  rintro ⟨w,rfl⟩ u
  simp only [assign,endAt,Frames.pack_pin];rfl

variable [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R] [Fintype E]
variable (e : Index D R ≃ Q)

def valid (s : V → Bool) (x : Choice G (I := D)) := (basis e).gains G (stamped G R s x)

theorem valid_iff (s : V → Bool) (x : Choice G (I := D)) :
    valid G e s x≠0 ↔ Coloring G s ∧ x ∈ Set.range (assign G) := by
  rw [valid,gains,Finset.prod_ne_zero_iff,← closed]
  simp only [basis,pairing,end_sign,flip,ite_ne_right_iff,Sum.inl.injEq,
    Prod.mk.injEq,Finset.mem_univ,forall_const,forall_and]
  unfold Coloring Valid
  simp only [Wire.next]
  grind

theorem value_one (s : V → Bool) (a : Coloring G s) (w : E → D) :
    valid G e s (assign G w)=1 := by
  have k := (valid_iff G e _ _).mpr ⟨a,w,rfl⟩
  apply Finset.prod_eq_one
  intro u t
  have n := (Finset.prod_ne_zero_iff.mp k) u t
  rw [show (basis e).U=matrix e from rfl,pairing] at n ⊢
  split <;> simp_all

end Holant.Framework.SignLayer
