import Holant.ChannelBlockSum

/-!
# Constructing a channel loop from one positive joint return

Only square endomorphisms on the original wire types occur. Two copies
of the joint return overlap on the second wire. Its marginal supplies
the middle normalization there. An input transposition followed by a wire
reversal then converts the trace into the weighted round trip.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Mixing (firstThird lastTwo)
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]

omit [Fintype Y] [DecidableEq Y] in
theorem undo_shuffle (M : Op (X × X)) :
    unshuffle M = reverseLast (M * shuffle 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [unshuffle,reverseLast,shuffle,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_and]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem reverse_pair (A : Op X) (B : Op Y) :
    reverseLast (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

omit [DecidableEq Y] in
theorem pad_entry (R : Op (X × Y)) (D : Op Y) (x z : X) (y w : Y) :
    (((1 : Op X) ⊗ₖ D) * R * ((1 : Op X) ⊗ₖ D)) (x,y) (z,w) =
      ∑ r, ∑ s, D y s * R (x,s) (z,r) * D r w := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Finset.sum_mul]

omit [DecidableEq Y] in
theorem wire_overlap {R : Op (X × Y)} (hR : R.IsHermitian) {D : Op Y} (hd : Dᴴ = D) :
    network R * (paired D D * (network R)ᴴ) =
      unshuffle (left (firstThird X R * lastTwo X
        (((1 : Op X) ⊗ₖ Dᵀ) * R * ((1 : Op X) ⊗ₖ Dᵀ)))) := by
  rw [Mixing.trace_pair]
  ext ⟨x,z⟩ ⟨y,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [unshuffle,Matrix.of_apply,Matrix.sum_apply,Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [paired,hd,Matrix.kronecker_apply,Matrix.conjTranspose_apply,network,Matrix.of_apply,
    Mixing.block,pad_entry,Matrix.transpose_apply,hR.apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transpose_hull {A D : Op X} (h : pack A ∈ hull (positivePowers D)) :
    pack Aᵀ ∈ hull (positivePowers Dᵀ) := by
  refine hull_substitution (v := pack A) (S := positivePowers D) (T := positivePowers Dᵀ)
    (f := fun v (p : X × X) => v (p.2,p.1)) (fun p => Regular.var _) ?_ h
  rintro _ ⟨n,rfl⟩
  exact subset_hull _ ⟨n,congrArg pack (Matrix.transpose_pow D (n+1)).symm⟩

variable {V : K → Matrix X Y ℂ} {u : Mixing.Tag β X}

theorem return_active (h : Supported V) : returnMatrix V = matrixAt pack (linear V) := by
  have c : Compression V V 1 1 := by
    refine ⟨by simp,by simp,h,?_⟩
    funext k
    simp [embed]
  simpa only [paired,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one,
    expand,Matrix.one_mul,Matrix.mul_one] using c.matrix_eq

theorem return_mem (hc : Γ.Closed)
    (ht : ∀ M ∈ Γ.gates (a.pair u), shuffle M ∈ Γ.gates (a.pair a))
    (hX : ∀ M ∈ Γ.gates (a.pair a), reverseLast M ∈ Γ.gates (a.pair u))
    (hV : choi V ∈ Γ.gates (a.pair b)) :
    returnMatrix V ∈ Γ.gates (a.pair u) := by
  have hx : sigma V ∈ Γ.gates a := by
    rw [sigma,← left_choi]
    exact Γ.trace _ hV
  have hy : (sigma (adj V))ᵀ ∈ Γ.gates b := by
    rw [sigma,← right_choi,Matrix.transpose_transpose]
    exact Γ.trace _ (Γ.order (.swap b a) _ hV)
  have hx' : normalizer V ∈ Γ.gates a :=
    Mixing.TypedReturns.Closed.hull_powers hc hx (normalizer_hull V)
  have hy' : (normalizer (adj V))ᵀ ∈ Γ.gates b :=
    Mixing.TypedReturns.Closed.hull_powers hc hy (transpose_hull (normalizer_hull (adj V)))
  have ha : paired (normalizer V) (normalizer V) ∈ Γ.gates (a.pair u) := by
    rw [paired,normalizer_star,← reverse_pair]
    exact hX _ (Γ.pair _ hx' _ hx')
  have hb : ((1 : Op X) ⊗ₖ (normalizer (adj V))ᵀ) ∈ Γ.gates (a.pair b) :=
    Γ.pair _ Γ.one _ hy'
  rw [return_formula,Matrix.mul_assoc,wire_overlap (choi_pos V).isHermitian (normalizer_star (adj V))]
  have hT := Γ.mul _ (Γ.mul _ hb _ hV) _ hb
  rw [undo_shuffle]
  have hD := Γ.trace _ (Γ.mul _ (Mixing.TypedReturns.firstThird_mem a hV)
    _ (Mixing.TypedReturns.lastTwo_mem a hT))
  exact Γ.mul _ ha _ (hX _ (Γ.mul _ hD _ (ht _ Γ.one)))

theorem loop_of_choi (h : Supported V) (hc : Γ.Closed)
    (ht : ∀ M ∈ Γ.gates (a.pair u), shuffle M ∈ Γ.gates (a.pair a))
    (hX : ∀ M ∈ Γ.gates (a.pair a), reverseLast M ∈ Γ.gates (a.pair u))
    (hV : choi V ∈ Γ.gates (a.pair b)) : Loop Γ a u V :=
  ⟨hc,ht,hX,(return_active h) ▸ return_mem hc ht hX hV⟩

end Holant.Channel.Register