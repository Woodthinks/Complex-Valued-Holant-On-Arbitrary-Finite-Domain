import Holant.ChannelFlagCooling
import Holant.TorusCoding

/-!
# Projectors from a selected price face

The optimal slack is a legal vertex variation. Cooling by the slack
detects occurrence in an optimal tuple. The common flow equates this
condition with survival in the selected edge alphabet.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Weight.Pattern

open Matrix Gauge Channel Channel.Corners Channel.Mixing Channel.Filtration Interpolation
open scoped Classical

variable {W C D X : Type} {I A : W → Type}
    [Fintype W] [Fintype C] [Fintype D] [∀ u, Fintype (I u)] [∀ u,Fintype (A u)]
    {P : Pattern C D I A} {L : C → Submodule ℚ (D → ℚ)} {V : ∀ u, Submodule ℝ (A u → ℝ)}
    {s : (Σ u,A u) → ℚ} {f : (Σ u,A u) → ℝ}

omit [Fintype C] [Fintype D] in
theorem Selection.costs (H : P.Selection L s) (h : P.Law L V f)
    (hs : lift s ∈ variations V) :
    ∃ w ∈ variations V, (∀ t, 0 ≤ w t) ∧ ∀ t, w t = 0 ↔ 0 < H.m t := by
  let t := offset H.a + P.change ℚ H.price
  have ht : t ∈ P.moves L := ⟨H.a,H.price,H.centered,H.allowed,rfl⟩
  refine ⟨lift (shifted s t H.level),
    shifted_in hs (h.toAllows.incl (lift_mem ht)) h.toAllows.one H.level,
    fun x => Rat.cast_nonneg.mpr (sub_nonneg.mpr (H.nonneg x)),fun x => ?_⟩
  rw [lift,shifted,Rat.cast_eq_zero,sub_eq_zero]
  exact H.active x

variable [Fintype X] [DecidableEq X] {S : Set (Op X)}

omit [Fintype C] [Fintype D] in
theorem Selection.projector (H : P.Selection L s) (h : P.Law L V f)
    (hs : lift s ∈ variations V) (u : W) (i : I u)
    (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (U : Rot X) (a : X → D) (ha : ∀ x, ∃ y, P.label u i y = a x)
    (ht : ∀ q ∈ extend (L (P.pin ⟨u,i⟩).1), realRotate U (q ∘ a) ∈ tangent S) :
    tab (rotateDiagonal U (fun x =>
      if P.survives H.m (P.pin ⟨u,i⟩).1 (a x) then 1 else 0)) ∈ cone (tab '' S) := by
  obtain ⟨w,hw,hn,he⟩ := H.costs h hs
  have eq (x : X) : P.survives H.m (P.pin ⟨u,i⟩).1 (a x) ↔
      ∃ y, P.label u i y = a x ∧ localize u w y = 0 := by
    rw [H.flow.observed]
    exact exists_congr fun y => and_congr_right fun _ => (he ⟨u,y⟩).symm
  simp only [eq]
  refine cool_support h1 hm U a _ (localize u f) (localize u w)
    (fun y => h.positive ⟨u,y⟩) (fun y => hn ⟨u,y⟩) ha (fun n => ?_)
  exact ht _ (h.log_mem u i _ ((V u).smul_mem _ (hw u)))

end Holant.Weight.Pattern