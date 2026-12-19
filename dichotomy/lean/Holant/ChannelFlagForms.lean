import Holant.ChannelFlagReachable
import Holant.ChannelFlagUniform

/-!
# Fine tensors in carrier coordinates

A component consists of a registered tensor and invertible pairs on
the remaining positions. Source variables occur contragrediently.
The primal and dual coefficients may have independent normalizations.
-/


set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {J K : Type} [Field K] {X : J → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

open Rigid

structure Form (K : Type) [Field K] (X : J → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] where
  U : Type
  [fu : Fintype U]
  [du : DecidableEq U]
  R : Type
  [fr : Fintype R]
  [dr : DecidableEq R]
  reg : U → J
  src : R → J
  dst : R → J
  sign : U → Bool
  a : R → Bool
  b : R → Bool
  f : Word (fun z => X (reg z)) → K
  d : Word (fun z => X (reg z)) → K
  flat : Uniform f d
  M : Pairs K (fun z => X (src z)) (fun z => X (dst z))
  N : Pairs K (fun z => X (src z)) (fun z => X (dst z))
  ns : ∀ r, Nonempty (X (src r))

namespace Form

attribute [instance] fu du fr dr

variable (A : Form K X)

abbrev Key :=
  Word (fun z => X (A.reg z)) × Word (fun z => X (A.src z)) × Word (fun z => X (A.dst z))

def onReg (g : Frames K X) : Frames K (fun z => X (A.reg z)) :=
  fun i => face (A.sign i) (g (A.reg i))

def onSrc (g : Frames K X) : Frames K (fun z => X (A.src z)) :=
  fun r => face (A.a r) (g (A.src r))

def onDst (g : Frames K X) : Frames K (fun z => X (A.dst z)) :=
  fun r => face (A.b r) (g (A.dst r))

def left (g : Frames K X) : Pairs K (fun z => X (A.src z)) (fun z => X (A.dst z)) :=
  fun r => framed (A.onSrc g r) (A.onDst g r) (A.M r)

def right (g : Frames K X) : Pairs K (fun z => X (A.src z)) (fun z => X (A.dst z)) :=
  fun r => framed (face true (A.onSrc g r)) (face true (A.onDst g r)) (A.N r)

def regw (w : Weights ℝ X) : Weights ℝ (fun z => X (A.reg z)) :=
  fun i => turn (A.sign i) (w (A.reg i))

def srcw (w : Weights ℝ X) : Weights ℝ (fun z => X (A.src z)) :=
  fun r => turn (A.a r) (w (A.src r))

def dstw (w : Weights ℝ X) : Weights ℝ (fun z => X (A.dst z)) :=
  fun r => turn (A.b r) (w (A.dst r))

def weight (w : Weights ℝ X) (x : A.Key) :=
  (∑ i, A.regw w i (x.1 i)) + Rigid.score (A.srcw w) (A.dstw w) x.2.1 x.2.2

def primal (g : Frames K X) (x : A.Key) :=
  forward (A.onReg g) A.f x.1 * ∏ r, (A.left g r).val (x.2.2 r) (x.2.1 r)

def dual (g : Frames K X) (x : A.Key) :=
  opposite (A.onReg g) A.d x.1 * ∏ r, (A.right g r).val (x.2.2 r) (x.2.1 r)

variable {w : Weights ℝ X} {g : Frames K X} {t : ℝ}

theorem separate (hc : ∀ i, ∑ x, w i x = 0)
    (h : ∀ x, A.primal g x ≠ 0 → A.weight w x ≤ t)
    (hd : ∀ x, A.dual g x ≠ 0 → t ≤ A.weight w x) :
    (∀ i x, w (A.reg i) x = 0) ∧ t = 0 ∧
      ∀ r, Filtered (A.srcw w r) (A.dstw w r) (A.left g r) := by
  let _ : ∀ r, Nonempty ((fun z => X (A.src z)) r) := A.ns
  have hf : Upper (A.left g) (A.srcw w) (A.dstw w) (forward (A.onReg g) A.f)
      (A.regw w) t :=
    fun r hr a b hab => h (r,a,b) (mul_ne_zero hr (prod_ne_zero_iff.mpr (fun i _ => hab i)))
  have hd' : Upper (A.right g) (-A.srcw w) (-A.dstw w) (opposite (A.onReg g) A.d)
      (-A.regw w) (-t) := by
    intro r hr a b hab
    have hn := hd (r,a,b) (mul_ne_zero hr (prod_ne_zero_iff.mpr (fun i _ => hab i)))
    simp only [weight,Rigid.score,Pi.neg_apply,sum_sub_distrib,sum_neg_distrib] at hn ⊢
    linarith
  obtain ⟨hr,ht,he⟩ := split_fine (A.flat.change (A.onReg g)).flat
    (fun i => turn_sum _ (hc (A.reg i))) (fun r => turn_sum _ (hc (A.src r)))
    (fun r => turn_sum _ (hc (A.dst r))) hf hd'
  exact ⟨fun i => (turned_zero (A.sign i)).mp (hr i),ht,he⟩

end Form


end Link
end Holant.Channel.Filtration