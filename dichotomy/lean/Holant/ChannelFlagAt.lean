import Holant.ChannelFlagRetag
import Holant.DescentPlace

/-!
# Simultaneous reduction of a template at arbitrary places

Only the coordinates of the primal and dual are adjoined to the
integers. Every place where these coordinates have integral lifts
restricts to this ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {p : I → D → D} {f d : Data ℂ I D}

theorem Anchor.large_at (h : Anchor p f d)
    (hf : ∀ x, IsAlgebraic ℚ (f x)) (hd : ∀ x, IsAlgebraic ℚ (d x)) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (v : Descent.Place k), N < ringChar k →
      ∀ (x y : Data v.A I D), v.A.subtype ∘ x = f → v.A.subtype ∘ y = d →
        Anchor p (v.reduce ∘ x) (v.reduce ∘ y) := by
  let U := Set.range f ∪ Set.range d
  let R := Algebra.adjoin ℤ U
  have ha : R.IsAlgebraic := by
    apply Algebra.isAlgebraic_adjoin_iff.mpr
    rintro _ (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hf a)
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hd a)
  have hR : ∀ r : R, IsAlgebraic ℤ r := ((Subalgebra.isAlgebraic_iff R).mp ha).1
  let F : Data R I D := fun x => ⟨f x,Algebra.subset_adjoin (Or.inl ⟨x,rfl⟩ : f x ∈ U)⟩
  let G : Data R I D := fun x => ⟨d x,Algebra.subset_adjoin (Or.inr ⟨x,rfl⟩ : d x ∈ U)⟩
  obtain ⟨N,hN⟩ := Anchor.large (f := F) (d := G) (ι := R.val.toRingHom) hR
    (fun _ _ he => Subtype.ext he) h
  refine ⟨N,fun k _ v hp x y ex ey => ?_⟩
  have hr : ∀ z ∈ R, z ∈ v.A := by
    intro z hz
    change z ∈ Algebra.adjoin ℤ U at hz
    induction hz using Algebra.adjoin_induction with
    | mem z m =>
      rcases m with ⟨a,rfl⟩|⟨a,rfl⟩
      · rw [← ex]
        exact (x a).property
      rw [← ey]
      exact (y a).property
    | algebraMap n => simp
    | add _ _ _ _ hi hj => exact v.A.add_mem _ _ hi hj
    | mul _ _ _ _ hi hj => exact v.A.mul_mem _ _ hi hj
  let φ : R →+* v.A := R.val.toRingHom.codRestrict v.A fun z => hr z z.property
  have hx : φ ∘ F = x := funext fun a => Subtype.ext (congrFun ex.symm a)
  have hy : φ ∘ G = y := funext fun a => Subtype.ext (congrFun ey.symm a)
  rw [← hx,← hy]
  exact hN k (v.reduce.comp φ) hp

end Holant.Channel.Filtration.Local
