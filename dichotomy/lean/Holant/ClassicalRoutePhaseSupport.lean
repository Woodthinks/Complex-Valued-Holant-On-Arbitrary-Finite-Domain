import Holant.ClassicalRoutePhaseAction

/-! Toral phase changes preserve which positions are paired and which
are reached by registration. This compares the two actual tensors
using the ready factorizations on their occupied branches. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Change

open Matrix Holant.Channel
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f g : Config D → ℂ}

theorem ProductChange.bond_iff (h : ProductChange f g) (hf : Ready f) (hg : Ready g) (i j : I) :
    hf.Bond i j ↔ hg.Bond i j := by
  have e : hg.ranks.rank {j,i} = hf.ranks.rank {j,i} := h.rank (Bundle.view D {j,i})
  exact ⟨fun b => ⟨b.1,b.2.1,e.trans b.2.2⟩,fun b => ⟨b.1,b.2.1,e.symm.trans b.2.2⟩⟩

end Holant.Pauli.Change

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local Change
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}

omit [DecidableEq D] in
private theorem change_ready (hg : W.CompleteAt g)
    (e : ∀ v a, ProductChange (W.ketAt f v a) (W.ketAt g v a))
    {v : V} {a : W.LabelsAt v} {c : ℂ} (hf : Ready (c • W.ketAt f v a)) :
    ∃ (d : ℂ) (hG : Ready (d • W.ketAt g v a)), ∀ i j, hf.Bond i j ↔ hG.Bond i j := by
  have hc : c ≠ 0 := fun eq => ready_live hf (by rw [eq,zero_smul])
  have hn : W.ketAt f v a ≠ 0 := fun eq => ready_live hf (by rw [eq,smul_zero])
  obtain ⟨d,hd,hs⟩ := hg v
  let hG := hs a (mt (e v a).symmetric.zero hn)
  exact ⟨d a,hG,((e v a).scaled hc (hd a)).bond_iff hf hG⟩

omit [DecidableEq D] in
theorem hit_of_productChange (hf : W.CompleteAt f) (hg : W.CompleteAt g)
    (e : ∀ v a, ProductChange (W.ketAt f v a) (W.ketAt g v a)) : W.hit f = W.hit g := by
  have starts_subset {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
      (hG : W.CompleteAt g) (he : ∀ v a, ProductChange (W.ketAt f v a) (W.ketAt g v a)) :
      ∀ x, W.starts f x → W.starts g x := by
    rintro x ⟨v,a,c,h,i,hh,rfl⟩
    obtain ⟨d,hg,hg'⟩ := change_ready hG he h
    exact ⟨v,a,d,hg,i,fun j h => hh j ((hg' i j).mpr h),rfl⟩
  have link_subset {f g : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
      (hG : W.CompleteAt g) (he : ∀ v a, ProductChange (W.ketAt f v a) (W.ketAt g v a)) :
      ∀ x y, W.link f x y → W.link g x y := by
    rintro x y (h|h|⟨v,a,c,h,i,j,hh,rfl,rfl⟩)
    · exact .inl h
    · exact .inr (.inl h)
    obtain ⟨d,hg,hg'⟩ := change_ready hG he h
    exact .inr (.inr ⟨v,a,d,hg,i,j,(hg' i j).mp hh,rfl,rfl⟩)
  have h₁ : W.starts f = W.starts g :=
    funext fun x => propext ⟨starts_subset hg e x,starts_subset hf (fun v a => (e v a).symmetric) x⟩
  have h₂ : W.link f = W.link g := funext fun x => funext fun y =>
    propext ⟨link_subset hg e x y,link_subset hf (fun v a => (e v a).symmetric) x y⟩
  rw [hit,hit,h₁,h₂]

theorem phased_hit (A : W.Diagonal r) (H : Pauli.Physical S)
    (w t : ∀ u, Directions (r.localDirections u))
    (hf : W.CompleteAt (filteredAt r w)) (hg : W.CompleteAt (r.updated w t)) :
    W.hit (filteredAt r w) = W.hit (r.updated w t) := by
  apply hit_of_productChange hf hg
  intro v a
  obtain ⟨c,hc,h⟩ := phase_formula A H a (w v) (t v)
  exact ⟨axisPhase A a (t v),fun i => (axisPhase A a (t v) i)ᴴ,c,hc,axisPhase_left A a (t v),h⟩

end Holant.Pauli.Sites.Selection
