import Framework.Descent

/-! The scalar cone of **all** transfers. This includes the singular
directions missed by the cone of the units. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Holant.Framework.Rows
open Matrix Holant.Interpolation
variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : Submonoid (Matrix D D ℂ)} {A B : Matrix D D ℂ}

def total (S : Submonoid (Matrix D D ℂ)) : Submonoid (Matrix D D ℂ) where
  carrier := {A | tab A ∈ cone (tab '' (S : Set (Matrix D D ℂ)))}
  one_mem' := subset_cone _ ⟨_,S.one_mem,rfl⟩
  mul_mem' {A B} hA hB := by
    apply right_cone B _ hA
    rintro V ⟨X,hX,e⟩
    apply left_cone V _ hB
    rintro W ⟨Y,hY,f⟩
    exact subset_cone _ ⟨_,S.mul_mem hX hY,by rw [tab_inj e,tab_inj f]⟩

theorem sub_total (S : Submonoid (Matrix D D ℂ)) : S ≤ total S :=
  fun _ h => subset_cone _ ⟨_,h,rfl⟩

theorem boundary_total {A : Matrix D D ℂ} (h : A ∈ boundary S) :
    A ∈ total S := by
  refine cone_mono ?_ h
  rintro _ ⟨X,hX,rfl⟩
  exact sub_total S hX.1

def Saturated (S : Submonoid (Matrix D D ℂ)) : Prop := total S ≤ S

theorem total_saturated (S : Submonoid (Matrix D D ℂ)) : Saturated (total S) := by
  intro A ha
  refine cone_mono ?_ ha
  rintro _ ⟨X,hX,rfl⟩
  exact hX

theorem Saturated.smul (sat : Saturated S) (ha : A ∈ S) (c : ℂ) : c • A ∈ S :=
  sat (show c • A ∈ total S from
    cone_smul (show tab A ∈ cone (tab '' (S : Set (Matrix D D ℂ))) from sub_total S ha) c)

theorem Saturated.closed (sat : Saturated S) :
    IsClosed {v : D × D → ℂ | mat v ∈ S} := by
  have e : {v : D × D → ℂ | mat v ∈ S} = cone (tab '' (S : Set (Matrix D D ℂ))) := by
    ext v
    constructor
    · exact fun h => subset_cone _ ⟨mat v,h,tab_mat v⟩
    · exact fun hv => sat (show mat v ∈ total S by
        change tab (mat v) ∈ cone _
        rwa [tab_mat])
  rw [e]
  exact hull_closed _

theorem Saturated.chains (sat : Saturated S) (ha : A ∈ S)
    {I : Set ℕ} (h : tab B ∈ cone ((fun k => tab (A^k)) '' I)) : B ∈ S := by
  apply sat
  refine cone_mono ?_ h
  rintro _ ⟨k,_,rfl⟩
  exact sub_total S (S.pow_mem ha _)

theorem transpose_total (tr : ∀ M ∈ S, Mᵀ ∈ S)
    (h : A ∈ total S) : Aᵀ ∈ total S := by
  intro P hp
  have k := h (MvPolynomial.rename Prod.swap P) (by
    rintro _ ⟨a, _, ⟨M, hM, rfl⟩, rfl⟩
    rw [MvPolynomial.eval_rename]
    exact hp _ ⟨a, _, ⟨Mᵀ,tr _ hM,rfl⟩,rfl⟩)
  rw [MvPolynomial.eval_rename] at k
  exact k

variable [Nonempty D]

theorem Saturated.periodic (sat : Saturated S) (full : ∀ M ∈ S, M ≠ 0 → IsUnit M)
    (ha : A ∈ units S) : Projective.FiniteOrder A := by
  by_contra h
  obtain ⟨P,_,hp,hb,hP⟩ := infinite_descent ha.2 h
  have mem : P ∈ S := by
    apply sat
    refine cone_mono ?_ hP
    rintro _ ⟨k,rfl⟩
    exact sub_total S (S.pow_mem ha.1 _)
  have u := full P mem (fun he => hp.ne' ((Rank.zero_iff _).mpr he))
  have := rank_of_det_ne_zero ((isUnit_iff_isUnit_det _ |>.mp u).ne_zero)
  omega

end Holant.Framework.Rows
