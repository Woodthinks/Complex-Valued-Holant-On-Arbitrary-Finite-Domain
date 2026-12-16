import Holant.ChannelPins

/-!
# Doubling elementary sites

The tensor and its adjoint occupy disjoint copies, with outputs exchanged
inside each loop type. On a wire the same construction is a transposition
of the output coordinates of an identity gate.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Pins

open Matrix Cook.Directed Cook.Directed.Bundle
open scoped Kronecker

variable {D I J F X Y : Type}

abbrev ports := pins (id : Port → Port)

def forward : Match (base.join base) ports := fun c =>
  { toFun := fun i => ⟨(c,Sum.elim (fun _ => false) (fun _ => true) i),rfl⟩
    invFun := fun i => if i.val.2 then .inr () else .inl ()
    left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
    right_inv := by
      rintro ⟨⟨d,b⟩,h⟩
      change d = c at h
      subst d
      cases b <;> rfl }

def backward : Match (base.join base) ports := fun c =>
  (Equiv.sumComm _ _).trans (forward c)

theorem physical_eq (T : Four D) :
    (site D id).encode (gram T) =
      relabel forward backward (together (physical T) (physical T)ᴴ) := by
  ext x y
  change T ((site D id).view x y) * star (T ((site D id).view y x)) =
    T (Cover.args _ _ _ _) * star (T (Cover.args _ _ _ _))
  refine congrArg₂ (· * ·) (congrArg T ?_) (congrArg star (congrArg T ?_))
  all_goals funext p; rcases p with ⟨_|_,_|_⟩ <;> rfl

variable [Fintype D] [DecidableEq D] {T : Four D}

theorem allowed_tensor (hb : Directed.Balanced T) : Allowed T id T := by
  rw [Allowed,Placement.Allows,physical_eq]
  exact (((one_shape (start_gate T)).openCone.together (balanced_gate hb))).relabel _ _

theorem Allowed.adjoint [Fintype I] [DecidableEq I] {p : I → Port} {f : (I → D) → ℂ}
    (hf : Allowed T p f) : Allowed T (Directed.opposite ∘ p) (star ∘ f) := by
  have h : (site D p).dual.Allows (start T) ((gram f)ᵀ) :=
    allows_dual (P := site D p) (M := gram f) (S := start T) hf
  have e : gram (star ∘ f) = (gram f)ᵀ := by
    ext x y
    simp [gram,mul_comm]
  rw [Allowed,e]
  exact (dual D p).inverse.move (M := (gram f)ᵀ) (S := start T) h

theorem vertex_tensor (hb : Directed.Balanced T) (b : Bool) :
    Allowed T (Directed.color (.tensor b)) (Directed.weight T (.tensor b)) := by
  cases b
  · exact (allowed_tensor hb).rename _ Directed.order.symm (fun i => by
      change Directed.order (Directed.order.symm i) = i
      rw [Equiv.apply_symm_apply])
  · exact (allowed_tensor hb).adjoint.rename _ Directed.order.symm (fun i => by
      change Directed.opposite (Directed.order (Directed.order.symm i)) = _
      rw [Equiv.apply_symm_apply]
      rfl)

abbrev wire (a : Bool) : Bool → Port := fun b => (a,b)

def exchange (a : Bool) : Match (pins (wire a)) (pins (wire a)) := fun _ =>
  { toFun := fun i => ⟨!i.val,i.property⟩
    invFun := fun i => ⟨!i.val,i.property⟩
    left_inv := by rintro ⟨_|_,_⟩ <;> rfl
    right_inv := by rintro ⟨_|_,_⟩ <;> rfl }

omit [Fintype D] [DecidableEq D] in
theorem wire_match (a : Bool) (x y : State (pins (wire a)) D) :
    x = pull (exchange a) y ↔
      x a ⟨false,rfl⟩ = y a ⟨true,rfl⟩ ∧ y a ⟨false,rfl⟩ = x a ⟨true,rfl⟩ := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,g⟩
    funext c i
    obtain ⟨b,e⟩ := i
    change a = c at e
    subst c
    cases b
    · exact h
    · exact g.symm

def equality (x : Bool → D) : ℂ := if x false = x true then 1 else 0

omit [Fintype D] in
theorem wire_eq (a : Bool) :
    (site D (wire a)).encode (gram equality) =
      relabel (fun _ => Equiv.refl _) (exchange a) (1 : Gate (pins (wire a)) D) := by
  ext x y
  change (if x a ⟨false,rfl⟩ = y a ⟨true,rfl⟩ then 1 else 0 : ℂ) *
    star (if y a ⟨false,rfl⟩ = x a ⟨true,rfl⟩ then 1 else 0 : ℂ) =
      (1 : Gate (pins (wire a)) D) x (pull (exchange a) y)
  simp only [Matrix.one_apply,wire_match]
  split_ifs <;> simp_all

def ends : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv := by decide
  right_inv := by decide

variable [Nonempty D]

theorem vertex_wire (T : Four D) (a : Bool) :
    Allowed T (Directed.color (.wire a)) (Directed.weight T (.wire a)) := by
  have h : Allowed T (wire a) equality := by
    rw [Allowed,Placement.Allows,wire_eq]
    exact (start_id _ _).relabel _ _
  exact h.rename _ ends (fun i => by cases i <;> rfl)

theorem vertex (hb : Directed.Balanced T) (k : Directed.Site) :
    Allowed T (Directed.color k) (Directed.weight T k) := by
  cases k with
  | tensor b => exact vertex_tensor hb b
  | wire a => exact vertex_wire T a

end Holant.Channel.Pins
