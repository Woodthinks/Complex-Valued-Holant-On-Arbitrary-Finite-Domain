import Holant.ConnectedTensor

/-! Separating a disconnected instance along a vertex cut. Restricting the
pin bijection preserves the order of the ports, including the ends of loops.
The two smaller instances use their own finite names for vertices and edges. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many

variable {D : Type} {F : Alphabet D}

/-- A nonempty instance is connected if a Boolean label that agrees at
the two ends of every edge is constant on the vertices. -/
def Connected (G : Instance F) : Prop :=
  0 < G.vertices ∧ ∀ χ : Fin G.vertices → Bool,
    (∀ e : Color G, χ ((ends G).symm (e,false)).1 = χ ((ends G).symm (e,true)).1) →
    ∀ v w, χ v = χ w

namespace Cut
open scoped Classical

variable (G : Instance F) (p : Fin G.vertices → Prop)

private def Closed : Prop :=
  ∀ e : Color G, p ((ends G).symm (e,false)).1 ↔ p ((ends G).symm (e,true)).1

private abbrev onSide (e : Color G) : Prop :=
  p ((ends G).symm (e,false)).1

private theorem pin_side (same : Closed G p)
    (u : Σ v, Fin (F.degree (G.graph.label v))) :
    p u.1 ↔ onSide G p ((ends G) u).1 := by
  have side (z : Color G × Bool) : p ((ends G).symm z).1 ↔ onSide G p z.1 := by
    rcases z with ⟨e,_|_⟩
    · exact Iff.rfl
    · exact (same e).symm
  simpa only [Equiv.symm_apply_apply] using side (ends G u)

private def ports :
    (Σ v : Subtype p, Fin (F.degree (G.graph.label v.val))) ≃
      {u : Σ v, Fin (F.degree (G.graph.label v)) // p u.1} where
  toFun u := ⟨⟨u.1.val,u.2⟩,u.1.property⟩
  invFun u := ⟨⟨u.val.1,u.property⟩,u.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def slots :
    {z : Color G × Bool // onSide G p z.1} ≃ Subtype (onSide G p) × Bool where
  toFun z := (⟨z.val.1,z.property⟩,z.val.2)
  invFun z := ⟨(z.1.val,z.2),z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sideEnds (same : Closed G p) :
    (Σ v : Subtype p, Fin (F.degree (G.graph.label v.val))) ≃ Subtype (onSide G p) × Bool :=
  (ports G p).trans (((ends G).subtypeEquiv (pin_side G p same)).trans (slots G p))

variable [DecidablePred p] (same : Closed G p)

private def piece : Instance F :=
  Diagram.ofWiring (V := Subtype p) (E := Subtype (onSide G p))
    { label := fun v => G.graph.label v.val
      pin := (sideEnds G p same).trans (Equiv.sumEmpty _ _).symm }

private def number : Subtype (onSide G p) ≃ Color (piece G p same) :=
  Fintype.equivFin _

private theorem smaller {v : Fin G.vertices} (hv : ¬ p v) :
    (piece G p same).vertices < G.vertices := by
  change Fintype.card (Subtype p) < G.vertices
  simpa only [Fintype.card_fin] using Fintype.card_subtype_lt (p := p) (x := v) hv

variable [Fintype D] [DecidableEq D]

private def weight (x y : Color G → D) (v : Fin G.vertices) : ℂ :=
  F.table (G.graph.label v) fun i =>
    let z := ends G ⟨v,i⟩
    if z.2 then y z.1 else x z.1

private theorem piece_entry (x y : Color G → D) :
    network (piece G p same)
        (fun a => x ((number G p same).symm a).val)
        (fun a => y ((number G p same).symm a).val) =
      ∏ v : Subtype p, weight G x y v.val := by
  rw [network_entry]
  let a := (Fintype.equivFin (Subtype p)).symm
  refine Fintype.prod_equiv a _ _ fun v => ?_
  apply congrArg (F.table (G.graph.label (a v).val))
  funext i
  let z := sideEnds G p same ⟨a v,i⟩
  let num := number G p same
  change (if z.2 then y (num.symm (num z.1)).val else x (num.symm (num z.1)).val) =
    (if z.2 then y z.1.val else x z.1.val)
  rw [Equiv.symm_apply_apply]

private theorem split_at (same : Closed G p) {v w : Fin G.vertices}
    (inside : p v) (outside : ¬ p w) :
    ∃ H K : Instance F, H.vertices < G.vertices ∧ K.vertices < G.vertices ∧
      ∃ e : Color G ≃ Color H ⊕ Color K, network G = cutTensor e (network H) (network K) := by
  let q := fun u => ¬ p u
  have other : Closed G q := fun e => not_congr (same e)
  let colors := (Equiv.sumCompl (onSide G p)).symm.trans
    (Equiv.sumCongr (number G p same) (number G q other))
  refine ⟨piece G p same,piece G q other,smaller G p same outside,
    smaller G q other (not_not.mpr inside),colors,?_⟩
  ext x y
  exact (network_entry G x y).trans
    ((Fintype.prod_subtype_mul_prod_subtype p (weight G x y)).symm.trans
      (congrArg₂ (· * ·) (piece_entry G p same x y).symm (piece_entry G q other x y).symm))

end Cut

/-- A disconnected instance with at least one vertex splits as a tensor
of two instances on strictly fewer vertices, after renumbering the colors. -/
theorem split_disconnected {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
    (G : Instance F) (hv : 0 < G.vertices) (h : ¬ Connected G) :
    ∃ H K : Instance F, H.vertices < G.vertices ∧ K.vertices < G.vertices ∧
      ∃ e : Color G ≃ Color H ⊕ Color K, network G = cutTensor e (network H) (network K) := by
  unfold Connected at h
  obtain ⟨χ,hχ⟩ := not_forall.mp (fun hc => h ⟨hv,hc⟩)
  obtain ⟨same,missing⟩ := Classical.not_imp.mp hχ
  obtain ⟨v,mismatch⟩ := not_forall.mp missing
  obtain ⟨w,different⟩ := not_forall.mp mismatch
  refine Cut.split_at G (fun u => χ u = χ v) ?_ (v := v) (w := w) rfl (Ne.symm different)
  intro e
  exact (congrArg (· = χ v) (same e)).to_iff

end Holant.Many
