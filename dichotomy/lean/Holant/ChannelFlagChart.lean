import Holant.ChannelFlagChangeGauge
import Holant.ChannelFlagCertificate

/-!
# The recursive data of the descent theorem

A change preserving the refined labels can only combine coordinates
with the same lifted degree. Hence the grading cover for the original
rotated chart also works for the chosen normal forms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Holant.Channel.Filtration
open Physical
open scoped Classical

variable {C W D : Type} {I : W → Type} [Fintype D] [DecidableEq D]
  [∀ u, Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D} {f : Input ℂ D I}

theorem source_row {g : Physical.Group ℂ C D} (hg : Respects p g)
    {v : W} {x : I v → D} (h : Many.Local.act pin g f v x ≠ 0) :
    ∃ y, f v y ≠ 0 ∧ kind pin p v y = kind pin p v x := by
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨y,right_ne_zero_of_mul hy,funext fun i => ?_⟩
  let a := pin ⟨v,i⟩
  have he : Fiber.entry (g a.1) a.2 (x i) (y i) ≠ 0 :=
    fun hz => left_ne_zero_of_mul hy (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  cases e : a.2 <;> rw [e] at he
  · exact ((hg _).1 _ _ he).symm
  exact (hg _).2 _ _ he

namespace Regular
theorem Covered.change {n : ℕ} (h : Covered pin p f n)
    {g : Physical.Group ℂ C D} (hg : Respects p g) :
    Covered pin p (Many.Local.act pin g f) n := by
  obtain ⟨Γ,gr,fi,σ,e,z,hz,hf⟩ := h
  refine ⟨Γ,gr,fi,σ,e,z,hz,?_⟩
  rintro ⟨γ,v⟩ x hx
  obtain ⟨y,hy,he⟩ := source_row (pin := pin) (f := f) hg (v := v) (x := x) hx
  refine Eq.trans ?_ (hf (γ,v) y hy)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (signed _) ((hz _ _ _).mpr (congrFun he i).symm)

end Regular
end Holant.Channel.Filtration

namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}


variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]


namespace Data
variable {X : Input v.A D I} (d : Data v pin X) (r : d.sites.Toral)
    (c : W → ℂ) (u : Many.Group C D)

def chart {normal : Input k D I → Prop} {p n : ℕ} {s : (Σ u,r.tuples u) → ℚ}
    {g : Input v.A D I} (hc : ∏ w,c w = d.form.scale)
    (hu : Physical.Respects (r.refined pin) u)
    (hs : Weight.lift s ∈ Weight.Pattern.variations r.values)
    (hm : Descent.Model v p (r.P pin) (r.refined pin) s
      (Local.act pin u (d.chartInput r c)) g)
    (hn : n.Coprime p)
    (hr : Regular.Covered pin (r.refined pin) (d.chartInput r c) n)
    (ht : Regular.Tested pin (r.refined pin) (Descent.reduce v g) n)
    (hb : Regular.Split pin (r.refined pin) (Descent.reduce v g) n)
    (ho : normal (Descent.reduce v g)) :
    Descent.Chart v p pin (Family v pin) normal X where
  A := r.tuples
  label := (r.P pin).label
  ℓ := r.refined pin
  f := Local.act pin u (d.chartInput r c)
  g := g
  L := r.prices pin
  V := r.values
  s := s
  prob := r.prob
  n := n
  coprime := hn
  specializes := d.change_specializes r c u hc
  occupied := d.change_occupied r c u hu
  model := hm
  law := r.law d.valid d.aligned
  stable := r.stable pin d.valid
  cost := hs
  cover := hr.change hu
  tested := ht
  splits := hb
  output := ho
  project H hz := d.project_change r c hc H hs u hu hm hz

end Data

end Holant.Many.Restart