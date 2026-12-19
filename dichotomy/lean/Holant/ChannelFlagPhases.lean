import Holant.ChannelFlagPalette

/-!
# Scalars on total labels

A phase is allowed to depend on the entire tuple of labels. Its
numerical norm and its unit value at the place are separate conditions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical
variable {k I D : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def Painted (M : Finset ℂ) (p : I → D → D) (f : Data ℂ I D) : Prop :=
  ∀ t, ∃ z : ℂ, star z * z = 1 ∧ ∀ x, z * part p t f x ∈ M

def Phases (v : Descent.Place k) (M : Finset ℂ) (p : I → D → D) (f : Data ℂ I D) : Prop :=
  ∀ t, ∃ z : ℂ, v.A.valuation z = 1 ∧ v.A.valuation (star z) = 1 ∧
    ∀ x, z * part p t f x ∈ M

def Determined (p : I → D → D) (f : Data ℂ I D) : Prop :=
  ∀ i x y, f x ≠ 0 → f y ≠ 0 →
    (∀ j, j ≠ i → p j (x j) = p j (y j)) → p i (x i) = p i (y i)

variable {N : ℕ} {M : Finset ℂ} {v : Descent.Place k} {p : I → D → D}

theorem Anchor.unscale {x y : Data k I D} {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Anchor p (a • x) (b • y)) : Anchor p x y := by
  simpa only [inv_smul_smul₀ ha,inv_smul_smul₀ hb] using
    h.scale (inv_ne_zero ha) (inv_ne_zero hb)

theorem Accept.slice (hM : Accept D I M v)
    (x y : Data v.A I D) (hd : v.A.subtype ∘ y = adj (v.A.subtype ∘ x))
    (h : Anchor p (v.A.subtype ∘ x) (v.A.subtype ∘ y)) {z : ℂ}
    (hz : v.A.valuation z = 1) (hw : v.A.valuation (star z) = 1)
    (ht : ∀ a, z * (x a : ℂ) ∈ M) :
    Anchor p (v.reduce ∘ x) (v.reduce ∘ y) := by
  let a : v.A := ⟨z,(v.A.valuation_le_one_iff _).mp hz.le⟩
  let b : v.A := ⟨star z,(v.A.valuation_le_one_iff _).mp hw.le⟩
  have ha : v.reduce a ≠ 0 := (v.unit_iff _).mpr hz
  have hb : v.reduce b ≠ 0 := (v.unit_iff _).mpr hw
  have hn : z ≠ 0 := fun e => ha ((congrArg v.reduce (Subtype.ext e : a = 0)).trans (map_zero _))
  have H := hM p (a • x) (b • y) ht
    (by
      change star z • (v.A.subtype ∘ y) = adj (z • (v.A.subtype ∘ x))
      rw [hd]
      funext i
      simp only [adj,Pi.smul_apply,smul_eq_mul,star_mul']
    ) (h.scale hn (star_ne_zero.mpr hn))
  refine Anchor.unscale ha hb ?_
  have eq (c : v.A) (r : Data v.A I D) :
      v.reduce c • (v.reduce ∘ r) = v.reduce ∘ (c • r) :=
    funext fun i => (map_mul v.reduce c (r i)).symm
  rwa [eq,eq]

theorem Approved.slice (hM : Approved D I M N) (hp : N < ringChar k)
    (x y : Data v.A I D) (hd : v.A.subtype ∘ y = adj (v.A.subtype ∘ x))
    (h : Anchor p (v.A.subtype ∘ x) (v.A.subtype ∘ y)) {z : ℂ}
    (hz : v.A.valuation z = 1) (hw : v.A.valuation (star z) = 1)
    (ht : ∀ a, z * (x a : ℂ) ∈ M) :
    Anchor p (v.reduce ∘ x) (v.reduce ∘ y) :=
  Accept.slice (hM k v hp) x y hd h hz hw ht

def slice (p : I → D → D) (t : I → D) (x : Data v.A I D) : Data v.A I D :=
  fun i => if labels p i = t then x i else 0


omit [DecidableEq I] [Fintype D] in
theorem map_slice {L : Type} [Field L] (φ : v.A →+* L) (t : I → D) (x : Data v.A I D) :
    φ ∘ (slice p t x) = part p t (φ ∘ x) := by
  funext i
  simp only [Function.comp_apply,slice,part]
  split <;> simp

end Holant.Channel.Filtration.Local
