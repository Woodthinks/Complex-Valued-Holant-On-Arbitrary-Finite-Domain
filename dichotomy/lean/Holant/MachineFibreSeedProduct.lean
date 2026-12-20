import Holant.MachineFibreSeedDetector
import Holant.MachineMatSeek

/-! A product of slot operators is enumerated through the disjoint union of its local tables. -/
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


include ops in
omit [DecidableEq I] [∀ i,DecidableEq (D i)] in
theorem some_product (p : ∀ x,(∀ i,Matrix (D i) (D i) (K x)) → Prop)
    (test : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (B : ∀ y,∀ i,Matrix (D i) (D i) (K (r y))),
      Computes code (fun y => enc (r y)) → (∀ i,MatRead code (e.pull r) (fun y => B y i)) →
      Tests code (fun y => p (r y) (B y))) :
    Tests enc (fun x => ∃ B,p x B) := by
  let Z := Σ i,D i × D i
  let unpack (x : X) (v : Z → K x) (i : I) : Matrix (D i) (D i) (K x) :=
    Matrix.of fun a b => v ⟨i,a,b⟩
  have h : Tests enc (fun x => ∃ v : Z → K x,p x (unpack x v)) := by
    apply (e.columns Z).existsSome _ (Index.columns_clock ops.clock Z)
    intro Y code r v hr hv
    have u := (Index.columns_item (ops.read r hr).clock v).mp hv
    exact test r (fun y => unpack (r y) (v y)) hr (fun i a b => u ⟨i,a,b⟩)
  apply h.iff
  intro x
  exact ⟨fun ⟨v,hv⟩ => ⟨unpack x v,hv⟩,fun ⟨B,hB⟩ => ⟨fun a => B a.1 a.2.1 a.2.2,hB⟩⟩

include ops hf in
omit [∀ i,DecidableEq (D i)] in
theorem product_action {B : ∀ x,∀ i,Matrix (D i) (D i) (K x)}
    (hB : ∀ i,MatRead enc e (fun x => B x i)) (a : ∀ i,D i) :
    e.Item false (fun _ => True) enc (fun x => (Weyl.kron (B x) *ᵥ f x) a) := by
  apply ops.sum_fixed (g := fun x b => Weyl.kron (B x) a b * f x b)
  intro b
  exact ops.mul (ops.prod_fixed (g := fun x i => B x i (a i) (b i))
    (fun i => hB i (a i) (b i))) (hf b)

include ops in
omit [Fintype I] [∀ i,Fintype (D i)] in
theorem updated_read {A : ∀ x,Matrix (D j) (D j) (K x)}
    (hA : MatRead enc e A) (i : I) :
    MatRead enc e (fun x => Function.update (fun k => (1 : Matrix (D k) (D k) (K x))) j (A x) i) := by
  by_cases h : i = j
  · subst i
    simpa only [Function.update_self] using hA
  · simpa only [Function.update_of_ne h] using MatRead.one ops (D i)

end Holant.Oracle.Chart.Seed
