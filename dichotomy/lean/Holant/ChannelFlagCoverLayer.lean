import Holant.ChannelFlagStrict
import Holant.ChannelFlagCoverMean

/-!
# Symmetric corrections on one layer of a cover

The block of a fixed weight drop is affine once all smaller weight
drops are fixed. Averaging over the deck group therefore gives a new
unitriangular correction that is constant across sheets on this layer.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

namespace Cover

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]


abbrev Board (K Γ C D : Type) [Field K] [Fintype D] [DecidableEq D] :=
  Physical.Group K (Γ × C) D

def raised (w : C → D → ℝ) (a : Γ × C) := w a.2

def shift (γ : Γ) (a : Board K Γ C D) : Board K Γ C D :=
  fun x => a (x.1*γ,x.2)

abbrev Addr (Γ C D : Type) := (Γ × C) × D × D

def gap (w : C → D → ℝ) (x : Addr Γ C D) : ℝ := w x.1.2 x.2.2 - w x.1.2 x.2.1

def entry (a : Board K Γ C D) (x : Addr Γ C D) : K := (a x.1).val x.2.1 x.2.2

structure Family (w : C → D → ℝ) (S : Set (Board K Γ C D)) : Prop where
  near : ∀ a ∈ S, Near (raised w) a
  translate : ∀ a ∈ S, ∀ γ, shift γ a ∈ S
  triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a*b⁻¹*c ∈ S

variable {w : C → D → ℝ} {S : Set (Board K Γ C D)}
    {a b c : Board K Γ C D} {δ : ℝ}

omit [Fintype Γ] [DecidableEq Γ] [Fintype C] [DecidableEq C] in
theorem Family.affine (h : Family w S)
    (hb : b ∈ S) (hc : c ∈ S) (e : ∀ x, gap w x < δ → entry a x = entry b x)
    (x : Addr Γ C D) (hx : gap w x ≤ δ) :
    entry (a*b⁻¹*c) x = entry a x - entry b x + entry c x := by
  have hh := ((h.near b hb).inv.mul (h.near c hc)).strict x.1
  exact Triangular.affine (A := a x.1) (B := b x.1) (C := c x.1)
    (δ := δ) hh (fun i j => e (x.1,i,j)) hx

omit [DecidableEq Γ] [Fintype C] [DecidableEq C] in
theorem Family.layer (h : Family w S) (ha : a ∈ S)
    (e : ∀ γ x, gap w x < δ → entry (shift γ a) x = entry a x)
    {p : ℕ} [CharP K p] (hp : (Fintype.card Γ).Coprime p) :
    ∃ b ∈ S, ∀ γ x, gap w x ≤ δ → entry (shift γ b) x = entry b x := by
  let T := {b : Board K Γ C D | b ∈ S ∧ ∀ x, gap w x < δ → entry b x = entry a x}
  let f := fun b : Board K Γ C D => fun x : {x : Addr Γ C D // gap w x ≤ δ} => entry b x.val
  have hm (b : Board K Γ C D) (hb : b ∈ T) (c : Board K Γ C D) (hc : c ∈ T) :
      ∃ z ∈ T, f z = f b - f a + f c := by
    refine ⟨b*a⁻¹*c,⟨h.triple b hb.1 a ha c hc.1,fun x hx => ?_⟩,?_⟩
    · rw [h.affine ha hc.1 hb.2 x hx.le,hb.2 x hx,hc.2 x hx,sub_self,zero_add]
    · exact funext fun x => h.affine ha hc.1 hb.2 x.val x.property
  obtain ⟨b,hb,m,he⟩ := Extension.affine_mean T f (a := a) ⟨ha,fun _ _ => rfl⟩ hm
    (fun γ => shift γ a) (fun γ => ⟨h.translate a ha γ,e γ⟩) hp
  refine ⟨b,hb.1,fun γ x hx => ?_⟩
  let y : Addr Γ C D := ((x.1.1*γ,x.1.2),x.2)
  change f b ⟨y,hx⟩ = f b ⟨x,hx⟩
  rw [he,he]
  apply congrArg (m * ·)
  refine Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun r => ?_
  simp only [f,y,entry,shift,Equiv.coe_mulLeft,mul_assoc]


end Cover

end Packed

end Holant.Channel.Filtration