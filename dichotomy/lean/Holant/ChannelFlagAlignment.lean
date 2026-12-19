import Holant.ChannelFlagVolume
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Relative position of two ordered bases

The two triangular tests below use only nonzero entries of change of
basis matrices. They identify one simultaneous ordering for all choices
of weakly increasing weights on the two bases. In particular computing a
pairing never requires searching over real weights.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n : ℕ} {b c d : Basis (Fin n) K V} {x y : Flag K V}

def Sorted (x : Flag K V) (b : Basis (Fin n) K V) :=
  Adapted x b ∧ Monotone (fun i => x.ht (b i))

theorem sorted_exists [Finite V] [FiniteDimensional K V] (x : Flag K V) :
    ∃ b : Basis (Index K V) K V, Sorted x b := by
  let g := common x x
  let a := fun i => x.ht (g i)
  let e := _root_.Tuple.sort a
  refine ⟨g.reindex e.symm,?_,?_⟩
  · intro v i h
    rw [Basis.repr_reindex_apply] at h
    rw [Basis.reindex_apply]
    exact first_common x x v _ h
  · simp only [Basis.reindex_apply,Equiv.symm_symm]
    exact _root_.Tuple.monotone_sort a

theorem sorted_frame {w : Fin n → ℝ} (b : Basis (Fin n) K V) (h : Box w) (m : Monotone w) :
    Sorted (frame b w h) b := by
  refine ⟨frame_adapted _ _ _,?_⟩
  simp only [frame_at]
  exact m

structure Refines (b d : Basis (Fin n) K V) (e : Equiv.Perm (Fin n)) : Prop where
  forward : ∀ i j, b.repr (d i) j ≠ 0 → j ≤ e i
  backward : ∀ i j, d.repr (b j) i ≠ 0 → e i ≤ j

variable {e f : Equiv.Perm (Fin n)}

theorem Refines.upper (h : Refines b d e) (hx : Sorted x b) (i : Fin n) :
    x.ht (d i) ≤ x.ht (b (e i)) :=
  by_coordinates x b _ (x.zero.symm.trans_le (x.zero_le _)) fun j hj => hx.2 (h.forward i j hj)

theorem Refines.lower (h : Refines b d e) (hx : Sorted x b) {v : V} {i : Fin n}
    (hv : d.repr v i ≠ 0) : x.ht (b (e i)) ≤ x.ht v := by
  rw [← b.sum_repr v,map_sum,Finsupp.finsetSum_apply] at hv
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [map_smul,Finsupp.smul_apply] at hj
  exact (hx.2 (h.backward i j (right_ne_zero_of_mul hj))).trans (hx.1 v j (left_ne_zero_of_mul hj))

theorem Refines.adapted (h : Refines b d e) (hx : Sorted x b) : Adapted x d :=
  fun _ i hi => (h.upper hx i).trans (h.lower hx hi)

theorem Refines.value (h : Refines b d e) (hx : Sorted x b) (i : Fin n) :
    x.ht (d i) = x.ht (b (e i)) :=
  (h.upper hx i).antisymm (h.lower hx (by simp))

variable [Finite V] [FiniteDimensional K V]

omit [Finite V] [FiniteDimensional K V] in
theorem refinement (hx : Adapted x b) (hd : Adapted x d)
    (hs : StrictMono (fun i => x.ht (b i))) : ∃ e, Refines b d e := by
  obtain ⟨e,he⟩ := matching b d
  have g := hx.preserve hd he
  exact ⟨e,fun i j h => hs.le_iff_le.mp ((hx _ _ h).trans_eq (g i).symm),
    fun i j h => hs.le_iff_le.mp ((g i).trans_le (hd _ _ h))⟩

def Aligned (b c : Basis (Fin n) K V) (e : Equiv.Perm (Fin n)) : Prop :=
  ∃ (d : Basis (Fin n) K V) (p : Equiv.Perm (Fin n)),
    Refines b d p ∧ Refines c d (p.trans e)

theorem aligned_exists (b c : Basis (Fin n) K V) : ∃ e, Aligned b c e := by
  obtain ⟨x,hx,hs⟩ := strict_frame b
  obtain ⟨y,hy,ht⟩ := strict_frame c
  have he : Fintype.card (Index K V) = Fintype.card (Fin n) := by
    simpa [Index] using finrank_eq_card_basis b
  let a := Fintype.equivOfCardEq he
  let g := (common x y).reindex a
  have h (z : Flag K V) (hz : Adapted z (common x y)) : Adapted z g := by
    intro v i hi
    rw [show g = (common x y).reindex a from rfl,Basis.repr_reindex_apply] at hi
    rw [show g = (common x y).reindex a from rfl,Basis.reindex_apply]
    exact hz _ _ hi
  obtain ⟨p,hp⟩ := refinement hx (h x (first_common _ _)) hs
  obtain ⟨q,hq⟩ := refinement hy (h y (second_common _ _)) ht
  exact ⟨p.symm.trans q,g,p,hp,by simpa [← Equiv.trans_assoc] using hq⟩

theorem Aligned.pair (h : Aligned b c e) (hx : Sorted x b) (hy : Sorted y c) :
    pairing x y = ∑ i, x.ht (b i) * y.ht (c (e i)) := by
  obtain ⟨d,p,hp,hq⟩ := h
  rw [pairing_eq (hp.adapted hx) (hq.adapted hy),← Equiv.sum_comp p (fun i => x.ht (b i) * y.ht (c (e i)))]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (hp.value hx i) (hq.value hy i)

end Holant.Channel.Filtration
