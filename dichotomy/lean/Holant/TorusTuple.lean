import Holant.TorusMass
import Holant.WeightStable

/-! The variation space is the sum of the local weight spaces, with
a constant term for vertices of degree zero. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus
variable {D : Type} {Q : ∀ i, Rot (K i)}

abbrev Rows (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) := {x : Config K // turn Q g x ≠ 0}

def prob (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) (x : Rows Q g) := mass Q g x.val

omit [∀ i, Nonempty (K i)] in
theorem positive (x : Rows Q g) : 0 < prob Q g x := Complex.normSq_pos.mpr x.property

omit [∀ i, Nonempty (K i)] in
theorem prob_total (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) (hn : NormOne g) :
    ∑ x, prob Q g x = 1 := by
  rw [← mass_total Q g hn,← Fintype.sum_subtype_add_sum_subtype
    (p := fun x => turn Q g x ≠ 0) (f := mass Q g)]
  symm
  apply add_eq_left.mpr
  exact sum_eq_zero fun x _ => by simp [mass,not_not.mp x.property]

def atSlot (R : ∀ i, Set (Op (K i))) (Q : ∀ i, Rot (K i)) (g : Config K → ℂ)
    (i : I) : Submodule ℝ (Rows Q g → ℝ) where
  carrier := {u | ∃ z ∈ toral (R i) (Q i), u = fun x => z (x.val i)}
  zero_mem' := ⟨0,Submodule.zero_mem _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,Submodule.add_mem _ ha hb,rfl⟩
  smul_mem' := by
    rintro r _ ⟨a,ha,rfl⟩
    exact ⟨r • a,Submodule.smul_mem _ _ ha,rfl⟩

def values (R : ∀ i, Set (Op (K i))) (Q : ∀ i, Rot (K i)) (g : Config K → ℂ) :
    Submodule ℝ (Rows Q g → ℝ) where
  carrier := {u | ∃ (c : ℝ) (w : I → Rows Q g → ℝ), (∀ i, w i ∈ atSlot R Q g i) ∧
    (fun _ => c) + ∑ i, w i = u}
  zero_mem' := by exact ⟨0,0,fun _ => Submodule.zero_mem _,by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,u,hu,rfl⟩ ⟨b,v,hv,rfl⟩
    refine ⟨a+b,u+v,fun i => Submodule.add_mem _ (hu i) (hv i),?_⟩
    simp only [Pi.add_apply,sum_add_distrib]
    exact add_add_add_comm (fun _ => a) (fun _ => b) _ _
  smul_mem' := by
    rintro r _ ⟨a,u,hu,rfl⟩
    refine ⟨r*a,r • u,fun i => Submodule.smul_mem _ _ (hu i),?_⟩
    rw [smul_add,smul_sum]
    rfl

omit [∀ i, Nonempty (K i)] in
theorem constant_mem (c : ℝ) : (fun _ => c) ∈ values R Q g :=
  ⟨c,0,fun _ => Submodule.zero_mem _,by simp⟩

omit [∀ i, Nonempty (K i)] in
theorem atSlot_le (i : I) : atSlot R Q g i ≤ values R Q g := by
  intro u hu
  refine ⟨0,Pi.single i u,fun j => ?_,?_⟩
  · by_cases e : j = i
    · subst j; simpa using hu
    simp [e]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
    rfl
  intro j _ hj; simp [hj]

theorem span (L : Choice R g) [Nonempty I] (u : Rows Q g → ℝ) (hu : u ∈ values R Q g) :
    ∃ w : I → Rows Q g → ℝ, (∀ i, w i ∈ atSlot R Q g i) ∧ ∑ i, w i = u := by
  obtain ⟨c,z,hz,rfl⟩ := hu
  let j := Classical.arbitrary I
  let a : Rows Q g → ℝ := fun _ => c
  have ha (i : I) : (Pi.single j a : I → Rows Q g → ℝ) i ∈ atSlot R Q g i := by
    by_cases h : i = j
    · subst i
      rw [Pi.single_eq_same]
      exact ⟨_,const_toral (L.site.one_mem j) (L.site.mul j) (Q j) c,rfl⟩
    simp [h]
  refine ⟨(Pi.single j a : I → Rows Q g → ℝ) + z, fun i => Submodule.add_mem _ (ha i) (hz i),?_⟩
  simp only [Pi.add_apply,sum_add_distrib]
  rw [sum_eq_single_of_mem j (mem_univ _),Pi.single_eq_same]
  intro i _ hi
  simp [hi]

theorem tilted (ht : Tiltable R Q g) (u : Rows Q g → ℝ) (hu : u ∈ values R Q g) :
    ∃ (f : Config K → ℂ) (c : ℝ), 0 < c ∧ Spot R f ∧
      (∀ x, turn Q f x ≠ 0 ↔ turn Q g x ≠ 0) ∧
      ∀ x : Rows Q g, mass Q f x.val = c * Weight.tilt (prob Q g) u x := by
  obtain ⟨b,w,hw,rfl⟩ := hu
  choose z hz he using fun i =>
    (show ∃ z ∈ toral (R i) (Q i), w i = fun x => z (x.val i) from hw i)
  obtain ⟨f,c,hc,hf,hm⟩ := ht z hz
  refine ⟨f,c / Real.exp b,div_pos hc (Real.exp_pos _),hf,fun x => ?_,fun x => ?_⟩
  · have e := congrArg (· = 0) (hm x)
    simpa [mass,hc.ne',(Real.exp_pos _).ne',ne_eq] using not_congr (eq_iff_iff.mp e)
  rw [hm,Weight.tilt,Pi.add_apply,Finset.sum_apply,Real.exp_add]
  simp only [he,prob]
  field_simp

end Torus
end Holant.Pauli.Change
