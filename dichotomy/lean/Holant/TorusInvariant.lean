import Holant.TorusRepresent
import Holant.TorusResponse

/-! Stability under conditional expectation for every admissible tilt. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus
variable {D : Type} {Q : ∀ i, Rot (K i)}

variable {p : Rows Q g → ℝ} {c : ℝ} {f : Config K → ℂ}
    {L : Choice R g} (H : L.Frames Q) (h : Represents Q g f p c)
    (hf : Spot R f) (hp : ∀ x, 0 < p x)
    {a : ∀ i, K i → D} (ha : ∀ i, Weight.Names (toral (R i) (Q i)) (a i))

omit [∀ i, Nonempty (K i)] in
include ha hp in
theorem fixes (i : I) (u) (hu : u ∈ atSlot R Q g i) :
    Weight.mean (a i ∘ letter Q g i) p u = u := by
  obtain ⟨b,hb,rfl⟩ := hu
  obtain ⟨q,_,he⟩ := (ha i).factor hb
  rw [show (fun x : Rows Q g => b (x.val i)) = q ∘ (a i ∘ letter Q g i)
    from funext fun x => he _]
  exact Weight.mean_fix _ _ hp q

include ha H h hf hp in
theorem preserves {i j : I} (hne : i ≠ j) (b : K j → ℝ) (hb : b ∈ toral (R j) (Q j)) :
    Weight.mean (a i ∘ letter Q g i) p (fun x => b (x.val j)) ∈ atSlot R Q g j := by
  obtain ⟨z,hz,w,hw,he,hm⟩ := H.observables hf (fun x => (h.live x).mp) hne b hb
  obtain ⟨q,_,hq⟩ := (ha i).factor hz
  refine ⟨w,hw,?_⟩
  have ht : (fun x : Rows Q g => w (x.val j)) = fun x => z (x.val i) :=
    funext fun x => (he _ ((h.live _).mpr x.property)).symm
  rw [ht]
  apply Weight.recover_mean (a i ∘ letter Q g i) _ hp _ _ q (fun x => hq (x.val i))
  intro d
  rw [Weight.combine,Weight.combine]
  have hx (k : K i) :
      Weight.marginal (letter Q g i) (fun x => p x * b (x.val j)) k =
      Weight.marginal (letter Q g i) (fun x => p x * z (x.val i)) k := by
    apply mul_left_cancel₀ h.scalar.ne'
    exact (h.moment i (fun x => b (x j)) k).trans
      ((hm k).trans (h.moment i (fun x => z (x i)) k).symm)
  rw [funext hx]

include ha H h hf hp in
theorem invariant [Fintype D] :
    Weight.Invariant (fun i => a i ∘ letter Q g i) p (atSlot R Q g) where
  pos x := (hp x).le
  fixes := fixes hp ha
  preserves i j u hu := by
    by_cases he : i = j
    · subst j
      rwa [fixes hp ha i u hu]
    obtain ⟨b,hb,rfl⟩ := hu
    exact preserves H h hf hp ha he b hb

end Torus
end Holant.Pauli.Change
