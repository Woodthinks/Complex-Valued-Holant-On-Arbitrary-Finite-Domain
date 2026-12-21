import Framework.HighInputs
import Framework.MaskSplit
import Framework.CubeLabel

/-! Three choices of equality pairs at the lone triple input. Each
choice gives a system of self-dual local masks. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Matrix
abbrev FourBits := Fin 4 → K

def turn (a : Fin 3) := Equiv.swap (1 : Fin 4) a.succ

def matching (a : Fin 3) : Code (Fin 4) where
  carrier := {x | x (turn a 0)=x (turn a 1) ∧ x (turn a 2)=x (turn a 3)}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := fun p q => ⟨congrArg₂ (·+·) p.1 q.1,congrArg₂ (·+·) p.2 q.2⟩
  smul_mem' k _ h := ⟨congrArg (k*·) h.1,congrArg (k*·) h.2⟩

theorem matching_dual (a : Fin 3) : Dual (matching a) := by
  let e := turn a
  have k (x y : FourBits) : x ⬝ᵥ y =
      (x (e 0)*y (e 0)+x (e 1)*y (e 1))+(x (e 2)*y (e 2)+x (e 3)*y (e 3)) := by
    rw [dotProduct,← Equiv.sum_comp e,Fin.sum_univ_four,add_assoc _ _ (x (e 3) * _)]
  intro y
  constructor
  · intro h x l
    rw [k,l.1,l.2,h.1,h.2,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero]
  · intro p
    let f := fun b c : K => ![b,b,c,c] ∘ e.symm
    have t (b c) : f b c ∈ matching a := by
      constructor <;> simp [f,e]
    have u := p (f 1 0) (t _ _)
    have v := p (f 0 1) (t _ _)
    simp only [k,f,Function.comp_apply,Equiv.symm_apply_apply] at u v
    constructor
    · simpa [plus_zero] using u
    · simpa [plus_zero] using v

theorem straight {x : FourBits} (m : x ∈ matching 0) : x 0=x 1 ∧ x 2=x 3 := by
  change x (turn 0 0)=x (turn 0 1) ∧ x (turn 0 2)=x (turn 0 3) at m
  rwa [show turn 0=Equiv.refl _ from by decide] at m

def layout (a : Fin 3) : (i : Tag) → Code (Fin (ar .triple i))
  | none => equal
  | some 0 => equal
  | some 1 => equal
  | some 2 => matching 0
  | some 3 => matching a

theorem layout_dual (a : Fin 3) (i : Tag) : Dual (layout a i) := by
  rcases i with _|i
  · exact equal_dual
  fin_cases i
  · exact equal_dual
  · exact equal_dual
  · exact matching_dual _
  · exact matching_dual _

theorem through (a : Fin 3) {v e : ℕ} (G : Graph .triple v e (Fin 4)) :
    ∃ j : Fin 4, 0 ≠ j ∧ ∃ u : Fin e → K,
      ∀ w, G.port u (bits {0,j}) w ∈ layout a (G.label w) := by
  obtain ⟨j,_,n,k⟩ := (dual_boundary G _ (layout_dual a)).short Finset.univ
    (Finset.mem_univ 0) (by simp) (fun x m => by
      rw [show mask Finset.univ x=x by ext;simp [mask]];exact m)
  exact ⟨j,n,(member G _).mp k⟩

end Holant.Framework.Examples
