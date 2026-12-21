import Framework.Frame

/-! The finite table for a through orientation controls all other
orientations meeting the same minimum rank. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace Holant.Framework.Rows
open Matrix Structure
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℂ)} {X Y V Z : Matrix D R ℂ} {C : Matrix R R ℂ}

def table (S : Submonoid (Matrix D D ℂ)) (Y V : Matrix D R ℂ) :
    Set (Set (Matrix R R ℂ)) :=
  {L | ∃ W ∈ S, Yᵀ*W*V ≠ 0 ∧ scalarOrbit (Yᵀ*W*V) = L}

structure Controlled (S : Submonoid (Matrix D D ℂ)) (Y V : Matrix D R ℂ) : Prop where
  finite : (table S Y V).Finite
  unit : ∀ W ∈ S, Yᵀ*W*V ≠ 0 → IsUnit (Yᵀ*W*V)

theorem Controlled.mono {T : Submonoid (Matrix D D ℂ)}
    (h : Controlled S Y V) (le : T ≤ S) : Controlled T Y V := by
  refine ⟨h.finite.subset ?_,fun W w => h.unit W (le w)⟩
  rintro _ ⟨W,w,n,e⟩
  exact ⟨W,le w,n,e⟩

namespace Frame

theorem compression (f : Frame S X Y) (g : Frame S V Z) :
    (∃ W ∈ S, Yᵀ*W*V=C) ↔ X*C*Zᵀ ∈ S := by
  constructor
  · rintro ⟨W,w,rfl⟩
    exact f.through g w
  · exact fun c => ⟨_,c,f.recover g C⟩

theorem bridge (f : Frame S X Y) (g : Frame S V Z) (det : Detected S)
    (m : X*C*Zᵀ ∈ S) (ne : C ≠ 0) : ∃ B, V*B*Yᵀ ∈ S ∧ IsUnit B := by
  have h : X*C*Zᵀ ≠ 0 := fun e => ne (by
    rw [← f.recover g C,e,Matrix.mul_zero,Matrix.zero_mul])
  obtain ⟨W,w,hn⟩ := det _ m h
  refine ⟨Zᵀ*W*X,g.through f w,g.unit f (g.through f w) ?_⟩
  intro e
  apply hn
  rw [Matrix.mul_assoc (X*C),Matrix.mul_assoc X,Matrix.trace_mul_comm X,
    Matrix.mul_assoc, e,Matrix.mul_zero,trace_zero]

theorem translate (f : Frame S X Y) (g : Frame S V Z) {B : Matrix R R ℂ}
    (m : X*C*Zᵀ ∈ S) (n : V*B*Yᵀ ∈ S) : C*B ∈ f.corner := by
  have e := S.mul_mem m n
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (X*C),g.pair,Matrix.mul_one,
    Matrix.mul_assoc X C B] at e
  exact e

theorem orbit_translate (A B : Matrix R R ℂ) (u : IsUnit B) :
    (fun t => t * B⁻¹) '' scalarOrbit (A*B) = scalarOrbit A := by
  have e : B*B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u)
  ext M
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,rfl⟩
    exact ⟨a,h,by simp only [Matrix.smul_mul,Matrix.mul_assoc,e,mul_one]⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨_,⟨a,h,rfl⟩,by simp only [Matrix.smul_mul,Matrix.mul_assoc,e,mul_one]⟩

theorem controlled (f : Frame S X Y) (g : Frame S V Z) (det : Detected S)
    (fin : (directions f.corner).Finite) : Controlled S Y V := by
  refine ⟨?_,fun _ w => f.unit g (f.through g w)⟩
  rcases (table S Y V).eq_empty_or_nonempty with e|⟨_,W,w,ne,_⟩
  · rw [e]; exact Set.finite_empty
  obtain ⟨B,b,u⟩ := f.bridge g det (f.through g w) ne
  apply (fin.image (fun L => (fun t => t * B⁻¹) '' L)).subset
  rintro _ ⟨A,a,n,rfl⟩
  have m := f.through g a
  exact ⟨_,⟨_,⟨f.translate g m b,(f.unit g m n).mul u⟩,rfl⟩,orbit_translate _ _ u⟩

theorem table_corner [Nonempty R] (f : Frame S X Y) :
    table S Y X = directions f.corner := by
  ext L
  constructor
  · rintro ⟨W,w,n,rfl⟩
    exact ⟨_,⟨f.through f w,f.unit f (f.through f w) n⟩,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨W,w,e⟩ := (f.compression f).mpr hA.1
    exact ⟨W,w,by rw [e]; exact hA.2.ne_zero,by rw [e]⟩

end Frame
end Holant.Framework.Rows
