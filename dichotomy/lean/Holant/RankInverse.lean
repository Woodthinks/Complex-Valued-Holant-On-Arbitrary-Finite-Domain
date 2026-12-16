import Holant.RankPrescribed

/-! A lossless return on an image gives its identity using a single
positive-power grid. No inverse is needed at a query. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable {A B U V P W : Mat D}

theorem inverse_step (S : Set (Mat D)) (hv : V ∈ S) (hu : IsUnit U)
    (h : Agrees A U V) (B : Mat D) (e : U * W = A * B) :
    Step S (A * B) W := by
  obtain ⟨g,rfl⟩ := hu
  have hw : W = g.inv * (A * B) := by
    rw [← e,← Matrix.mul_assoc,g.inv_val,one_mul]
  refine ⟨[V],by simp [hv],?_⟩
  rw [hw]
  have hc := (positive_hull (point_regular (Units.coeHom (Mat D))) g).2
  apply right_cone (A*B) _ (hull_le_cone _ hc)
  rintro M ⟨_,⟨k,rfl⟩,hM⟩
  have he : g.val ^ (k+1) = M := by
    rw [point,map_pow] at hM
    exact tab_inj hM
  rw [← he,(h.pow (k+1)).action B]
  exact subset_cone _ ⟨⟨V^(k+1),⟨k+1,1,Set.mem_singleton _,mul_one _⟩⟩,rfl⟩

theorem mul_corner (hp : P * P = P) (B : Mat D) : P * corner P B = P * B * P := by
  rw [corner,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,mul_sub,mul_one,hp,sub_self,add_zero]

theorem corner_right (hp : P * P = P) (B : Mat D) : corner P B * P = P * B * P := by
  rw [corner,add_mul,Matrix.mul_assoc (P*B),hp,sub_mul,one_mul,hp,sub_self,add_zero]

theorem from_supported (S : Set (Mat D)) (hb : B ∈ S) (hp : P * P = P)
    (hl : P * B = B) (hr : B * P = B) (ht : Through P B) : Step S B P := by
  have he : corner P B * P = P * B := by rw [corner_right hp,hl,hr]
  have hg : Agrees P (corner P B) B := ⟨B,he,by rw [hr,hl]⟩
  simpa only [hl] using inverse_step S hb ht hg B he

end Holant.Rank
