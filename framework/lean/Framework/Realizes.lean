import Framework.Contract
import Framework.Transverse

/-! Certificates on a specified active boundary, with an exact count
of labelled vertices. A conjugate marginal needs only a permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Ports
open Glue
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D] [DecidableEq D]
variable {F : Alphabet D} {s t : Finset A} {f : Table A D} {n m : ℕ}

def Realizes (F : Alphabet D) (s : Finset A) (f : Table A D) (n : ℕ) : Prop :=
  ∃ G : Diagram F s, G.vertices = n ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, val G x = c * f x

def starTable (f : Table A D) : Table A D := fun x => conj (f x)

def swap (s : Finset A) : ↥(both s) ≃ ↥(both s) where
  toFun p := ⟨(p.val.1,!p.val.2),mem_both.mpr ((mem_both (p := p.val)).mp p.property)⟩
  invFun p := ⟨(p.val.1,!p.val.2),mem_both.mpr ((mem_both (p := p.val)).mp p.property)⟩
  left_inv := by rintro ⟨⟨i,_|_⟩,h⟩ <;> rfl
  right_inv := by rintro ⟨⟨i,_|_⟩,h⟩ <;> rfl

theorem Realizes.flip (h : Realizes F (both s) (marginal f s) n) :
    Realizes F (both s) (starTable (marginal f s)) n := by
  obtain ⟨G,v,c,nz,e⟩ := h
  refine ⟨rename G (swap s),v,c,nz,fun x => ?_⟩
  rw [val,eval_rename,starTable,hermitian]
  exact e (Ports.flip x)

omit [DecidableEq A] in
theorem Realizes.start (G : Diagram F A) (c : ℂ) (nz : c ≠ 0) (e : ∀ x, G.eval x = c*f x) :
    Realizes F Finset.univ f G.vertices := by
  let q : (↥(Finset.univ : Finset A)) ≃ A := Equiv.subtypeUnivEquiv (Finset.mem_univ)
  refine ⟨rename G q.symm,rfl,c,nz,fun x => ?_⟩
  rw [val,eval_rename]
  exact e x

variable [Nonempty D]

theorem Realizes.reduce (h : Realizes F s f n) (g : Realizes F s (starTable f) m) (le : t ⊆ s) :
    Realizes F (both t) (marginal f t) (n+m) := by
  obtain ⟨G,vg,c,hc,eg⟩ := h
  obtain ⟨H,vh,d,hd,eh⟩ := g
  have nz : copies (s \ t) D ≠ 0 := by unfold copies; exact_mod_cast Fintype.card_ne_zero
  refine ⟨contract le G H,by rw [contract_size,vg,vh],c*d / copies (s \ t) D,
    div_ne_zero (mul_ne_zero hc hd) nz,fun x => ?_⟩
  apply mul_left_cancel₀ nz
  rw [contract_eval,← mul_assoc,mul_div_cancel₀ _ nz,marginal,red,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [eg,eh,starTable,mul_mul_mul_comm]

omit [Nonempty D] [Fintype A] in
theorem Realizes.witness (h : Realizes F s f n) (ev : Even s.card)
    (bad : ¬ Small f s) :
    ∃ G : Diagram F (Fin s.card), G.vertices = n ∧ G.eval ≠ 0 ∧ ¬ Structure.Pairing G.eval := by
  obtain ⟨G,vg,c,hc,e⟩ := h
  let H := rename G s.equivFin
  let ι : Fin s.card → A := fun j => (s.equivFin.symm j).val
  have eq (x : A → D) : H.eval (x ∘ ι) = c * f x := by
    rw [← e,val]
    unfold H
    rw [eval_rename]
    congr 1
    funext j
    simp [ι]
  have fail : ¬ Structure.Pairing H.eval := by
    intro hp
    apply bad
    intro i hi
    have si := (pairing ev).mp hp
    obtain ⟨u,_,hu,cu,cut⟩ := si (s.equivFin ⟨i,hi⟩) (Finset.mem_univ _)
    refine ⟨u.image ι,Finset.image_subset_iff.mpr (fun j _ => (s.equivFin.symm j).property),
      Finset.mem_image.mpr ⟨_,hu,by simp [ι]⟩,Finset.card_image_le.trans cu,?_⟩
    have inj : Function.Injective ι :=
      Subtype.val_injective.comp s.equivFin.symm.injective
    have key (x y : A → D) :
        paste u (x ∘ ι) (y ∘ ι) = paste (u.image ι) x y ∘ ι := by
      funext j
      simp [paste,inj.eq_iff]
    apply Sep.unscale hc
    intro x y
    simpa only [key,eq] using cut (x ∘ ι) (y ∘ ι)
  exact ⟨H,vg,fun z => fail ((pairing ev).mpr (z.symm ▸ small_zero _)),fail⟩

end Holant.Framework.Ports
