import Framework.BundlePair
import Framework.Twin

/-! A tensor product of directed ordinary representatives remains ordinary, with the same graph in the two factors. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace Holant.Framework.Bundled
open _root_.Holant.Directed

variable {D L : Type} [Fintype D] [Fintype L] (T : Four D) (R : Four L)

omit [Fintype D] [Fintype L] in
theorem arguments (i j k l : D × L) :
    join T R (Cover.args i j k l)=
      T (Cover.args i.1 j.1 k.1 l.1)*R (Cover.args i.2 j.2 k.2 l.2) := by
  refine congrArg₂ (· * ·) (congrArg T ?_) (congrArg R ?_) <;>
    funext ⟨a,b⟩ <;> cases a <;> cases b <;> rfl

omit [Fintype D] [Fintype L] in
theorem loops (a : Bool) (i j k l : D × L) :
    loop (join T R) a i j k l = loop T a i.1 j.1 k.1 l.1 * loop R a i.2 j.2 k.2 l.2 := by
  cases a <;> exact arguments T R _ _ _ _

theorem separate (f : D → ℂ) (g : L → ℂ) :
    (∑ x : D × L, f x.1 * g x.2)=(∑ x, f x)*(∑ y, g y) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem three (f : D → D → D → ℂ) (g : L → L → L → ℂ) :
    (∑ x : D × L, ∑ y : D × L, ∑ z : D × L, f x.1 y.1 z.1 * g x.2 y.2 z.2)=
    (∑ x, ∑ y, ∑ z, f x y z)*(∑ x, ∑ y, ∑ z, g x y z) := by
  rw [← separate (fun x => ∑ y, ∑ z, f x y z) (fun x => ∑ y, ∑ z, g x y z)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← separate (fun y => ∑ z, f x.1 y z) (fun y => ∑ z, g x.2 y z)]
  exact Finset.sum_congr rfl fun y _ => separate (f x.1 y.1) (g x.2 y.2)

theorem balance (h : Balanced T) (p : Balanced R) : Balanced (join T R) := by
  intro a i j
  simp only [loops,star_mul',mul_mul_mul_comm
    (loop T _ _ _ _ _) (loop R _ _ _ _ _)]
  rw [three (fun k u v => loop T a i.1 k u v * star (loop T a j.1 k u v))
      (fun k u v => loop R a i.2 k u v * star (loop R a j.2 k u v)),
    three (fun k u v => loop T a k j.1 u v * star (loop T a k i.1 u v))
      (fun k u v => loop R a k j.2 u v * star (loop R a k i.2 u v)),h,p]

variable [DecidableEq D] [DecidableEq L]

omit [Fintype D] [Fintype L] in
theorem weights : weight (join T R) = Twin.labels (weight T) (weight R) := by
  funext k x
  rcases k with (_|_)|b
  · rfl
  · change star (_*_)=star _ * star _
    rw [star_mul'];rfl
  change Fin 2 → D × L at x
  change (if x 0=x 1 then (1:ℂ) else 0)=
    (if (x 0).1=(x 1).1 then 1 else 0)*(if (x 0).2=(x 1).2 then 1 else 0)
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

theorem ordinary (ht : Ordinary T) (hr : Ordinary R) : Ordinary (join T R) := by
  intro a b c G X Y Z _ _ _ u v w
  apply pass G T R ht hr u v w
  intro x y z
  rw [output,weights,Twin.synchronized]
  refine congrArg₂ (· * ·) (congrArg (G.graph.eval (weight T)) ?_)
    (congrArg (G.graph.eval (weight R)) ?_)
  all_goals funext i; rcases i with i | i | i <;> rfl

end Holant.Framework.Bundled
