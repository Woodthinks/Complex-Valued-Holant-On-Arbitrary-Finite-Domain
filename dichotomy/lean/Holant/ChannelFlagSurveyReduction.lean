import Holant.ChannelFlagSurveyPalette

/-!
# The reduction of a system of fine tuples

Every original tile survives. Its indexing data, including the order
of the two endpoints of each pure pair, are retained definitionally.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Matrix Finset Controlled Descent
open scoped Classical

variable {k R D : Type} [Field k] [Fintype R] [DecidableEq R]
    [Fintype D] [DecidableEq D] {E : R → Format D}
    {s : R → Bool} {v : Place k} {h l : Local.Data v.A R D}

theorem all_units (v : Place k) (a : v.A) (h : v.reduce a ≠ 0) : IsUnit a := by
  by_contra hn
  exact h (v.vanish _ hn)

namespace Survey

variable (S : Survey E s (v.A.subtype ∘ h) (v.A.subtype ∘ l))

def Cohesive {f d : Local.Data ℂ R D} (S : Survey E s f d) := ∀ t,(S.tile t).cohesive

abbrev Reduced := ∀ t,(S.tile t).Reduction v.A.subtype v.reduce s h l

theorem available [Nonempty D] {b : ℕ} {M : Finset ℂ} (hv : Large v D b M)
    (hb : Fintype.card R ≤ b)
    (he : v.A.subtype ∘ l = Local.adj (v.A.subtype ∘ h))
    (hm : Local.EntryPalette M (v.A.subtype ∘ h)) (hc : S.Cohesive) :
    Nonempty (Reduced (v := v) (h := h) (l := l) S) := by
  refine ⟨fun t => Classical.choice ((S.tile t).reduce
    (fun _ _ e => Subtype.ext e) (all_units v) (S.represents t) (hc t) ?_)⟩
  exact (S.fine t).survive hv hb he hm ((S.tile t).live (S.represents t))

def take (g : Reduced (v := v) (h := h) (l := l) S) :
    Survey E s (v.reduce ∘ h) (v.reduce ∘ l) where
  T := S.T
  fine := S.fine
  tile t := (g t).tile
  represents t := (g t).represents
  cover := by
    intro x hx
    apply S.cover
    intro e
    have he : h x = 0 := Subtype.ext e
    exact hx (by rw [Function.comp_apply,he,map_zero])

end Survey

variable {C W : Type} {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {pin : (Σ u,I u) ≃ C × Bool} {F : C → Format D}
    {f d : Input v.A D I}

namespace Surveys

variable (S : Surveys pin F (complexify v f) (complexify v d))

def Cohesive {x y : Input ℂ D I} (A : Surveys pin F x y) := ∀ w,(A w).Cohesive

abbrev Reduced := ∀ w, Survey.Reduced (v := v) (h := f w) (l := d w) (S w)

def take (g : Reduced (v := v) (f := f) (d := d) S) : Surveys pin F (reduce v f) (reduce v d) :=
  fun w => Survey.take (v := v) (h := f w) (l := d w) (S w) (g w)

theorem available [Nonempty D] {b : ℕ} {M : Finset ℂ} (hv : Large v D b M)
    (hb : ∀ w,Fintype.card (I w) ≤ b)
    (he : ∀ w, complexify v d w = Local.adj (complexify v f w))
    (hm : ∀ w, Local.EntryPalette M (complexify v f w)) (hc : Cohesive S) :
    Nonempty (Reduced (v := v) (f := f) (d := d) S) :=
  ⟨fun w => Classical.choice (Survey.available (v := v) (h := f w) (l := d w)
    (S w) hv (hb w) (he w) (hm w) (hc w))⟩

end Surveys
end Holant.Channel.Filtration.Physical
