import Holant.MachineFibreSeedDetection

/-! The inverse witnesses the dual trace form. The two rectangular matrices place and read the answer in the terminal alphabet. -/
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


variable {L : Type} [Fintype L]

def Readout {k : Type} [Field k] (f : (∀ i,D i) → k) (j : I) (free : I → Prop)
    (U : Matrix L (D j × D j) k) (V : Matrix (D j × D j) L k) (M : Matrix L L k) : Prop :=
  ∃ P,Projected f j free P ∧ U * P * V = M

include ops in
theorem projector_read {A R : ∀ x,Matrix L L (K x)}
    (hA : MatRead enc e A) (hR : MatRead enc e R) :
    MatRead enc e (fun x => projector (A x) (R x)) := by
  intro a b
  exact ops.mul (ops.mul (ops.inv (ops.nat (.const _ (Fintype.card L)))) (hA a.1 a.2)) (hR b.2 b.1)

variable {free : X → I → Prop} (hfree : ∀ i,Tests enc (fun x => free x i))
include ops hf hfree

theorem projected_test {P : ∀ x,Matrix (D j × D j) (D j × D j) (K x)} (hP : MatRead enc e P) :
    Tests enc (fun x => Projected (f x) j (free x) (P x)) := by
  apply MatRead.some ops
  intro Y code r A hr hA
  let g := ops.read r hr
  have d := detected_test g (fun a => (hf a).read _ hr) j (fun i => (hfree i).read _ hr) hA
  apply MatRead.some g
  intro Z src u R hu hR
  let k := g.read u hu
  have a := hA.read u hu
  exact (d.read _ hu).and (((MatRead.mul k hR a).eq (MatRead.one k _)).and
    (((hP.read r hr).read u hu).eq (projector_read k a hR)))

theorem readout_test {U : ∀ x,Matrix L (D j × D j) (K x)}
    {V : ∀ x,Matrix (D j × D j) L (K x)} {M : ∀ x,Matrix L L (K x)}
    (hU : MatRead enc e U) (hV : MatRead enc e V) (hM : MatRead enc e M) :
    Tests enc (fun x => Readout (f x) j (free x) (U x) (V x) (M x)) := by
  apply MatRead.some ops
  intro Y code r P hr hP
  let g := ops.read r hr
  exact (projected_test g (fun a => (hf a).read _ hr) j (fun i => (hfree i).read _ hr) hP).and
    ((MatRead.mul g (MatRead.mul g (hU.read _ hr) hP) (hV.read _ hr)).eq (hM.read _ hr))

end Holant.Oracle.Chart.Seed
