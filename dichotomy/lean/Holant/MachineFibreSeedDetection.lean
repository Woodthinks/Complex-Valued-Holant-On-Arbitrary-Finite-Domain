import Holant.MachineFibreSeedProduct

/-! Testing a candidate line requires product transport on all inclusion-minimal witness sets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Seed
open Matrix

variable {I X : Type} {K : X → Type} {enc : X → Word} {e : Index K}
  [Fintype I] [DecidableEq I] [∀ x,Field (K x)]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  (ops : e.RingOps false (fun _ => True) enc)
  {f : ∀ x,(∀ i,D i) → K x}
  (hf : ∀ a,e.Item false (fun _ => True) enc (fun x => f x a))
  (j : I)


theorem some_fixed {U : Type} [Fintype U] {p : X → U → Prop}
    (h : ∀ i,Tests enc (fun x => p x i)) :
    Tests enc (fun x => ∃ i,p x i) := by
  have t : Tests enc (fun x => ∀ i,¬ p x i) := Known.all fun i => (h i).not
  exact t.not.iff (fun x => by simp)

include ops hf
theorem transported_test (S : Finset I) {A : ∀ x,Matrix (D j) (D j) (K x)} (hA : MatRead enc e A) :
    Tests enc (fun x => Transported (f x) j S (A x)) := by
  refine (hA.eq (MatRead.zero ops _ _)).not.and ?_
  apply some_product ops
  intro Y code r B hr hB
  let g := ops.read r hr
  refine Known.and (Known.all fun i => (Known.const code (i ∉ S)).imp ((hB i).eq (MatRead.one g (D i)))) ?_
  have k := fun a => (hf a).read r hr
  have u := product_action g k (B := fun y =>
    Function.update (fun i => (1 : Matrix (D i) (D i) (K (r y)))) j (A (r y)))
    (updated_read g j (hA.read _ hr))
  have v := product_action g k hB
  apply Known.iff (Known.all (p := fun y a =>
    (Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) (K (r y)))) j (A (r y))) *ᵥ f (r y)) a =
    (Weyl.kron (B y) *ᵥ f (r y)) a) (fun a => (u a).eq (v a)))
  intro y
  exact funext_iff.symm

theorem admits_test (S : Finset I) : Tests enc (fun x => Admits (f x) j S) := by
  apply MatRead.some ops
  intro Y code r A hr hA
  let g := ops.read r hr
  refine (transported_test g (fun a => (hf a).read _ hr) j S hA).and ?_
  apply (e.pull r).every _ g.clock
  intro Z src u c hu hc
  exact ((hA.read _ hu).eq (MatRead.smul (g.read u hu) (MatRead.one (g.read u hu) (D j)) hc)).not

variable {free : X → I → Prop} (hfree : ∀ i,Tests enc (fun x => free x i))
include hfree
theorem minimal_test (S : Finset I) :
    Tests enc (fun x => Minimal (f x) j (free x) S) :=
  (Known.all fun i => (Known.const enc (i ∈ S)).imp ((Known.const enc (i ≠ j)).and (hfree i))).and
    ((admits_test ops hf j S).and (Known.all fun T =>
      (Known.const enc (T ⊂ S)).imp (admits_test ops hf j T).not))

theorem detected_test {A : ∀ x,Matrix (D j) (D j) (K x)} (hA : MatRead enc e A) :
    Tests enc (fun x => Detected (f x) j (free x) (A x)) :=
  (hA.eq (MatRead.zero ops _ _)).not.and
    ((Known.const enc (Fintype.card (D j) = 1)).or (some_fixed fun S =>
      (minimal_test ops hf j hfree S).and (transported_test ops hf j S hA)))

end Holant.Oracle.Chart.Seed
