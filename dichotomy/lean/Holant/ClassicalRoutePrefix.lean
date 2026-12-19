import Holant.ClassicalRouteActualPath

/-! Comparing a pure prefix followed by the selected pair with the same
physical display on a second prefix forces the second local branch to
use the same formal partner. The two prefixes may carry different
sector labels at their common formal end. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}

theorem visitRows_step (H : Pauli.Physical S) (hf : W.Flat f)
    (he : ∀ p, N.e p = Equiv.refl D) (v : V) (i j : W.Positions v) (hn : i ≠ j)
    (a : W.LabelsAt v) {c : ℂ} (ha : Change.Ready (c • W.ketAt f v a)) :
    let Y := W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
    let T := W.visitRows H hf he v i j hn
    ∃ M, Step (W.firstSpace v i a) (W.edgeSectors Y (T.b a)) M (T.maps a) (ha.Bond i j) := by
  obtain ⟨M,hM⟩ := W.transition_step i j a hf hn ha
  refine ⟨M,?_⟩
  change Step (W.firstSpace v i a)
    ((W.item (N.σ ⟨v,j.1⟩)).L.matrixSector
      ((W.wireIndex he ⟨v,j.1⟩).axis j.2)
      ((W.wireIndex he ⟨v,j.1⟩).label (a j.1))) M _ _
  rw [(W.wireIndex he ⟨v,j.1⟩).transfer]
  exact hM

theorem bond_after_prefix (H : Pauli.Physical S) (hf : W.Flat f)
    (he : ∀ p, N.e p = Equiv.refl D) {x : W.Formal} {v : V}
    {i j : W.Positions v} (s : Schedule W he x ⟨⟨v,i.1⟩,i.2⟩)
    {t : (W.item x.1).J} {a b : W.LabelsAt v} {c d : ℂ}
    {A B : Map (D × D) (D × D)} {M N' : Op (D × D)}
    (ha : Change.Ready (c • W.ketAt f v a)) (hb : Change.Ready (d • W.ketAt f v b))
    (h : ha.Bond i j) (hk : 1 < (W.edgeSectors x t).rank)
    (p : Step (W.edgeSectors x t) (W.firstSpace v i a) M A True)
    (q : Step (W.edgeSectors x t) (W.firstSpace v i b) N' B True)
    (hA : (s.rows H hf).relation t (a i.1) A)
    (hB : (s.rows H hf).relation t (b i.1) B) : hb.Bond i j := by
  let T := W.visitRows H hf he v i j h.2.1.symm
  let P := s.rows H hf
  let S' := P.append T H (W.edgeSectors_sectors _)
  obtain ⟨F,hF⟩ := W.visitRows_step H hf he v i j h.2.1.symm a ha
  obtain ⟨G',hG'⟩ := W.visitRows_step H hf he v i j h.2.1.symm b hb
  have hF' : Step (W.firstSpace v i a) _ F _ True :=
    (propext (iff_true_intro h)) ▸ hF
  have rA : T.relation (a i.1) (T.b a) (T.maps a) := ⟨a,rfl,rfl,rfl,map_live hF⟩
  have rB : T.relation (b i.1) (T.b b) (T.maps b) := ⟨b,rfl,rfl,rfl,map_live hG'⟩
  have rA' : S'.relation t (T.b a) (A * T.maps a) :=
    (P.append_relation T H (W.edgeSectors_sectors _)).mpr ⟨_,_,_,hA,rA,rfl⟩
  have rB' : S'.relation t (T.b b) (B * T.maps b) :=
    (P.append_relation T H (W.edgeSectors_sectors _)).mpr ⟨_,_,_,hB,rB,rfl⟩
  have k : Step (W.edgeSectors x t)
      (W.edgeSectors (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩) (T.b a))
      (M * F) (A * T.maps a) True := by
    simpa only [and_self] using p.comp hF'
  exact (S'.pure_agrees H rA' rB' hk k (q.comp hG')).2

end Holant.Pauli.Sites.Selection
