import Holant.ChannelFlagUnitPalette
import Holant.ChannelFlagCertificate

/-!
# Retaining the tuple support

For every visible label tuple the residue gives an anchor, in particular
a nonzero pairing. Reduction thus preserves the support of complete
label tuples, without requiring every coordinate to survive.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration
open Finset
open scoped Classical

namespace Local
variable {k I D : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {N : ℕ} {M : Finset ℂ} {v : Descent.Place k} {p : I → D → D}

theorem Accept.parts (hM : Accept D I M v)
    (x y : Data v.A I D) (hd : v.A.subtype ∘ y = adj (v.A.subtype ∘ x))
    (hu : ∀ t,Uniform p (part p t (v.A.subtype ∘ x)))
    (hc : UnitPalette v M p (v.A.subtype ∘ x)) :
    Profile p (v.reduce ∘ x) (v.reduce ∘ y) ∧
    (∀ t, part p t (v.A.subtype ∘ x) ≠ 0 → part p t (v.reduce ∘ x) ≠ 0) := by
  have hs (t : I → D) : v.A.subtype ∘ Local.slice p t y = adj (v.A.subtype ∘ Local.slice p t x) := by
    rw [map_slice,map_slice,hd]
    funext u
    simp only [part,adj]
    split <;> simp
  have ha (t : I → D) (ht : part p t (v.A.subtype ∘ x) ≠ 0) :
      Anchor p (part p t (v.reduce ∘ x)) (part p t (v.reduce ∘ y)) := by
    obtain ⟨z,a,hz,ha,hz'⟩ := hc t
    rw [← map_slice,← map_slice]
    refine hM.adjust _ _ (hs t) ?_ hz ha ?_
    · rw [hs,map_slice]
      exact (hu t).anchor ht
    change ∀ s, z * (phaseProduct a s * (v.A.subtype ∘ Local.slice p t x) s) ∈ M
    rw [map_slice]
    exact hz'
  constructor
  · intro t
    by_cases he : part p t (v.A.subtype ∘ x) = 0
    · rw [← map_slice] at he
      have ex : Local.slice p t x = 0 := funext fun u => Subtype.ext (congrFun he u)
      have ey : Local.slice p t y = 0 := by
        have hh := hs t
        rw [he] at hh
        exact funext fun u => Subtype.ext ((congrFun hh u).trans (star_zero ℂ))
      left
      rw [← map_slice,← map_slice,ex,ey]
      simp [Function.comp_def]
      rfl
    exact Or.inr (ha t he)
  intro t ht he
  exact (ha t ht).nz (by rw [he]; simp [pairing])

theorem Approved.parts (hM : Approved D I M N) (hp : N < ringChar k)
    (x y : Data v.A I D) (hd : v.A.subtype ∘ y = adj (v.A.subtype ∘ x))
    (hu : ∀ t,Uniform p (part p t (v.A.subtype ∘ x)))
    (hc : UnitPalette v M p (v.A.subtype ∘ x)) :
    Profile p (v.reduce ∘ x) (v.reduce ∘ y) ∧
    (∀ t, part p t (v.A.subtype ∘ x) ≠ 0 → part p t (v.reduce ∘ x) ≠ 0) :=
  Accept.parts (hM k v hp) x y hd hu hc

end Local

namespace Physical
variable {k C W D : Type} {I : W → Type} [Field k] [Fintype D] [DecidableEq D]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Descent.Place k}
  {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D}

omit [∀ u,DecidableEq (I u)] [Fintype D] in
theorem support_part (f : Input k D I) (u : W) (t : I u → D) :
    Supported pin p f u t ↔ Local.part (fun i => p (edge pin u i)) t (f u) ≠ 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩ he
    have h := congrFun he x
    have ht : Local.labels (fun i => p (edge pin u i)) x = kind pin p u x := rfl
    rw [Local.part,ite_eq_left ht] at h
    exact hx h
  intro h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  by_cases ht : Local.labels (fun i => p (edge pin u i)) x = t
  · rw [Local.part,ite_eq_left ht] at hx
    exact ⟨x,hx,ht⟩
  rw [Local.part,ite_eq_right ht] at hx
  exact False.elim (hx rfl)

open Descent
theorem transfer_at {M : Finset ℂ} (hM : ∀ u, Local.Accept D (I u) M v)
    (x y : Input v.A D I)
    (hd : ∀ u,complexify v y u = Local.adj (complexify v x u))
    (hu : ∀ u t, Local.Uniform (fun i => p (edge pin u i))
      (Local.part (fun i => p (edge pin u i)) t (complexify v x u)))
    (hc : ∀ u, Local.UnitPalette v M (fun i => p (edge pin u i)) (complexify v x u)) :
    profiles pin p (reduce v x) (reduce v y) ∧
    (∀ u t, Supported pin p (complexify v x) u t → Supported pin p (reduce v x) u t) ∧
    ReplayOp.Realizes v (complexify v x) (reduce v x) (reduce v y) := by
  have h u := (hM u).parts (x u) (y u) (hd u) (hu u) (hc u)
  refine ⟨fun u => (h u).1, fun u t => ?_, fun u => ?_⟩
  · rw [support_part,support_part]
    exact (h u).2 t
  have e : star (complexify v x u) = complexify v y u := (hd u).symm
  rw [e]
  exact ReplayOp.Models.outer (x u) (y u)

theorem transfer {M : Finset ℂ} {N : ℕ} (hM : ∀ u, Local.Approved D (I u) M N)
    (hp : N < ringChar k) (x y : Input v.A D I)
    (hd : ∀ u,complexify v y u = Local.adj (complexify v x u))
    (hu : ∀ u t, Local.Uniform (fun i => p (edge pin u i))
      (Local.part (fun i => p (edge pin u i)) t (complexify v x u)))
    (hc : ∀ u, Local.UnitPalette v M (fun i => p (edge pin u i)) (complexify v x u)) :
    profiles pin p (reduce v x) (reduce v y) ∧
    (∀ u t, Supported pin p (complexify v x) u t → Supported pin p (reduce v x) u t) ∧
    ReplayOp.Realizes v (complexify v x) (reduce v x) (reduce v y) :=
  transfer_at (fun u => hM u k v hp) x y hd hu hc

end Physical
end Holant.Channel.Filtration
