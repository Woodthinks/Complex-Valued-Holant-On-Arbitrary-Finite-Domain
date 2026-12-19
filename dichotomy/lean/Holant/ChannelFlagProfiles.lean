import Holant.ChannelFlagPart
import Holant.ChannelFlagRegular

/-!
# Profiles on the graph and its regular cover

A profile is the collection of local tests on the total-weight
components. It is inherited by every lift. In particular, admissible
determinant-one filtrations keep both arrays and their distinguished
duals bounded in the transported bases.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


variable [Fintype W] [Fintype C]

def profiles (f d : Input K D I) :=
  ∀ v, Local.Profile (fun i => p (edge pin v i)) (f v) (d v)

def atVertex (g : Group K C D) (v : W) : Group K (I v) D :=
  fun i => if dual pin v i then Triangular.flip ((g (edge pin v i))⁻¹)
    else g (edge pin v i)

def atWeight (w : C → D → ℝ) (v : W) (i : I v) (j : D) :=
  signed (dual pin v i) (w (edge pin v i) j)

omit [Fintype W] [Fintype C] in
theorem at_action (g : Group K C D) (f : Input K D I) (v : W) :
    Local.action (Local.plain (atVertex pin g v)) (f v) = Many.Local.act pin g f v := by
  funext x
  refine sum_congr rfl fun y _ => congrArg (· * f v y) ?_
  refine prod_congr rfl fun i _ => ?_
  change (atVertex pin g v i).val (x i) (y i) =
    Fiber.entry (g (edge pin v i)) (dual pin v i) (x i) (y i)
  cases e : dual pin v i <;> simp [atVertex,e,Triangular.flip,Fiber.entry]

omit [Fintype W] [Fintype C] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem at_respects {g : Group K C D} (h : Respects p g) (v : W) :
    Respects (fun i => p (edge pin v i)) (atVertex pin g v) := by
  intro i
  unfold atVertex
  split
  · exact ⟨fun j k e => ((h _).2 k j e).symm,fun j k e => ((h _).1 k j e).symm⟩
  · exact h _

omit [Fintype W] [Fintype C] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem at_centered {w : C → D → ℝ} (h : Centered p w) (v : W) :
    Centered (fun i => p (edge pin v i)) (atWeight pin w v) := by
  intro i t
  cases e : dual pin v i <;> simp [atWeight,e,signed,h (edge pin v i) t]

variable {f d : Input K D I} {g : Group K C D} {w : C → D → ℝ}

omit [Fintype W] [Fintype C] in
theorem profiles.semistable (h : profiles pin p f d) : Semistable pin p f := by
  intro g hg w hw v t ht
  have a := (h v).feasible (at_respects pin p hg v) (at_centered pin p hw v) (t := t) ht
  rw [at_action] at a
  exact a

omit [Fintype W] [Fintype C] in
theorem profiles.dual (h : profiles pin p f d) (hg : Respects p g) (hw : Centered p w)
    (hs : Safe pin (Many.Local.act pin g f) w) (v : W) :
    Local.Safe (Local.action (Local.opposite (atVertex pin g v)) (d v)) (-atWeight pin w v) := by
  apply (h v).dualSafe _ (at_respects pin p hg v) _ (at_centered pin p hw v)
  rw [at_action]
  exact hs v

omit [Fintype W] [Fintype C] in
theorem profiles.up {Γ : Type} [_root_.Group Γ] (σ : C × Bool → Γ)
    (h : profiles pin p f d) : profiles (Regular.pinUp pin σ) (Regular.labels p Γ)
      (Regular.copies Γ f) (Regular.copies Γ d) :=
  fun x => h x.2


end Physical

end Holant.Channel.Filtration