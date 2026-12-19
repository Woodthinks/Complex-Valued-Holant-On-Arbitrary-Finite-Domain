import Holant.ChannelFlagConstraint

/-!
# Preserving a prescribed apartment and a positive gap

On any common apartment the rounding step is ordinary averaging.
A strict gap is retained if it is weak in every sample of positive mass
and strict in at least one such sample.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

variable {x y z : Flag K V} {b : Basis J K V}

variable {t : ℝ}

theorem Between.adapt (h : Between x y z t) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : Adapted x b) (hy : Adapted y b) : Adapted z b := by
  have u := h.upper ht hu
  obtain ⟨c,_,_,hz,he⟩ := h
  intro v j hj
  rw [← c.sum_repr v,map_sum,Finsupp.finsetSum_apply] at hj
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [map_smul,Finsupp.smul_apply] at hi
  have hv : c.repr v i ≠ 0 := left_ne_zero_of_mul hi
  have hc : b.repr (c i) j ≠ 0 := right_ne_zero_of_mul hi
  refine (u (b j)).trans (le_trans ?_ (hz v i hv))
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx _ _ hc) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (hy _ _ hc) ht)

namespace Law

variable [Fintype I] (p : Law I)

theorem congr {f g : I → ℝ} (h : ∀ i, 0 < p.mass i → f i = g i) : p.avg f = p.avg g := by
  refine sum_congr rfl fun i _ => ?_
  rcases (p.nonneg i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  · rw [h i hp]

theorem strict {f g : I → ℝ} (h : ∀ i, 0 < p.mass i → f i ≤ g i)
    (e : ∃ i, 0 < p.mass i ∧ f i < g i) : p.avg f < p.avg g := by
  obtain ⟨i,hi,hg⟩ := e
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,mul_lt_mul_of_pos_left hg hi⟩
  rcases (p.nonneg j).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h j hp) hp.le

variable [Finite V] [FiniteDimensional K V] (a : I → Flag K V)

theorem center_adapted (b : Basis J K V)
    (h : ∀ i, 0 < p.mass i → Adapted (a i) b) : Adapted (p.center a) b := by
  let A := fun _ : Unit => V
  let C := {x : Tuple K A | Adapted (x ()) b}
  have hc : Region C := by
    refine ⟨(closed_adapted b).preimage (continuous_apply (A := fun _ : Unit => Flag K V) ()),?_⟩
    exact fun hx hy ht hu hz => (hz ()).adapt ht hu hx hy
  exact p.centers_mem (fun i _ => a i) hc h

omit [Finite V] [FiniteDimensional K V] in
theorem mean_box (b : Basis J K V) : Box (fun j => p.avg (fun i => (a i).ht (b j))) := by
  intro j
  exact ⟨(p.const (-1)).symm.trans_le (p.mono fun i => (coordinate_box (a i) b j).1),
    (p.mono fun i => (coordinate_box (a i) b j).2).trans_eq (p.const 1)⟩

variable [Fintype J]

theorem pairing_mean (ha : ∀ i, 0 < p.mass i → Adapted (a i) b)
    (hx : Adapted x b) :
    p.avg (fun i => pairing x (a i)) = pairing x (frame b _ (p.mean_box a b)) := by
  rw [pairing_eq hx (frame_adapted _ _ _)]
  refine Eq.trans (p.congr (g := fun i => ∑ j, x.ht (b j) * (a i).ht (b j))
    (fun i hi => pairing_eq hx (ha i hi))) ?_
  simp only [p.sum,p.scale,frame_at]

theorem center_formula (ha : ∀ i, 0 < p.mass i → Adapted (a i) b) :
    p.center a = frame b _ (p.mean_box a b) := by
  let z := frame b _ (p.mean_box a b)
  have hz : Adapted z b := frame_adapted _ _ _
  have hc := p.center_adapted a b ha
  have e := p.least a z
  simp only [error,squared,p.sub,p.add,p.const,p.scale] at e
  rw [p.pairing_mean a ha hc,p.pairing_mean a ha hz] at e
  apply squared_zero.mp
  change squared (p.center a) z = 0
  apply le_antisymm _ (squared_nonneg _ _)
  unfold squared
  unfold z at *
  linarith

theorem center_value (ha : ∀ i, 0 < p.mass i → Adapted (a i) b) (j : J) :
    (p.center a).ht (b j) = p.avg (fun i => (a i).ht (b j)) := by
  rw [p.center_formula a ha,frame_at]

theorem center_gap (ha : ∀ i, 0 < p.mass i → Adapted (a i) b) (j k : J)
    (h : ∀ i, 0 < p.mass i → (a i).ht (b j) ≤ (a i).ht (b k))
    (e : ∃ i, 0 < p.mass i ∧ (a i).ht (b j) < (a i).ht (b k)) :
    (p.center a).ht (b j) < (p.center a).ht (b k) := by
  rw [p.center_value a ha j,p.center_value a ha k]
  exact p.strict h e

end Law

end Holant.Channel.Filtration
