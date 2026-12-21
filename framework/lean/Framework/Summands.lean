import Framework.Averaging

/-! Equivariant splittings and complementary actions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.FiniteAction
open Matrix
variable {G D L H : Type} [Group G] [Fintype D] [Fintype L] [Fintype H]
  {A : G → Matrix D D ℂ} {B : G → Matrix L L ℂ} {C : G → Matrix H H ℂ}
  {X : Matrix D L ℂ} {Y : Matrix L D ℂ}

/-- Split a rectangular map through its image. -/
theorem generalized_inverse [DecidableEq D] [DecidableEq L] (X : Matrix D L ℂ) :
    ∃ Y : Matrix L D ℂ, X*Y*X=X := by
  let f := X.toLin'
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨v,hv⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (u ∘ₗ v),?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  change f ∘ₗ (u ∘ₗ v) ∘ₗ f = f
  apply LinearMap.ext
  intro x
  have h1 := LinearMap.congr_fun hv (f.rangeRestrict x)
  have h2 := LinearMap.congr_fun hu (f.rangeRestrict x)
  change v (f x) = f.rangeRestrict x at h1
  change f (u (v (f x))) = f x
  rw [h1]
  exact congrArg Subtype.val h2

theorem Arrow.comp {Z : Matrix L H ℂ} (h : Arrow A B X) (k : Arrow B C Z) :
    Arrow A C (X*Z) := by
  constructor
  · rw [← Matrix.mul_assoc,h.left]
  · rw [Matrix.mul_assoc,k.right]
  · intro g
    rw [← Matrix.mul_assoc,h.map,Matrix.mul_assoc,k.map,Matrix.mul_assoc]

structure Split (A : G → Matrix D D ℂ) (B : G → Matrix L L ℂ)
    (X : Matrix D L ℂ) (Y : Matrix L D ℂ) : Prop where
  fwd : Arrow A B X
  rev : Arrow B A Y
  xyx : X*Y*X=X
  yxy : Y*X*Y=Y

theorem Arrow.split [Fintype G] [DecidableEq D] [DecidableEq L]
    (h : Arrow A B X) (a : Law A) (b : Law B) : ∃ Y, Split A B X Y := by
  obtain ⟨Z,hz⟩ := generalized_inverse X
  let Y := avg fun g => B g * Z * A g⁻¹
  have y : Arrow B A Y := averaging b a _
  have he : X*Y*X=X := by
    unfold Y avg
    rw [Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_sum, Matrix.sum_mul]
    have term (g : G) : X*(B g*Z*A g⁻¹)*X = X := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc, ← h.map,
        Matrix.mul_assoc _ (A _),h.map g⁻¹,
        ← Matrix.mul_assoc _ X (B g⁻¹), Matrix.mul_assoc (A g) X Z,
        Matrix.mul_assoc (A g),hz,h.map,Matrix.mul_assoc,b _ _,mul_inv_cancel,h.right]
    simp only [term]
    exact avg_const (G := G) _
  refine ⟨Y*X*Y,h,(y.comp h).comp y,?_,?_⟩
  · simp only [← Matrix.mul_assoc,he]
  · have w : Y*X*Y*X=Y*X := by rw [Matrix.mul_assoc Y,Matrix.mul_assoc Y,he]
    simp only [← Matrix.mul_assoc,w]

theorem Split.swap (s : Split A B X Y) : Split B A Y X :=
  ⟨s.rev,s.fwd,s.yxy,s.xyx⟩

theorem Split.idem (s : Split A B X Y) : (X*Y)*(X*Y) = X*Y := by
  rw [← Matrix.mul_assoc,s.xyx]

def rest (A : G → Matrix D D ℂ) (P : Matrix D D ℂ) (g : G) := A g - P*A g

theorem Split.rest_law (s : Split A B X Y) (a : Law A) : Law (rest A (X*Y)) := by
  have p := s.fwd.comp s.rev
  intro g k
  unfold rest
  rw [sub_mul,mul_sub,mul_sub,← Matrix.mul_assoc (A g),p.map,
    Matrix.mul_assoc (X*Y) (A g),a _ _, ← Matrix.mul_assoc _ (X*Y) (A k),
    Matrix.mul_assoc (X*Y) (A g), p.map, ← Matrix.mul_assoc (X*Y),s.idem,
    Matrix.mul_assoc (X*Y),a _ _,sub_self,sub_zero]

theorem Split.rest_one (s : Split A B X Y) :
    rest A (X*Y) 1 = A 1 - X*Y := by
  rw [rest,(s.fwd.comp s.rev).right]

theorem Split.rest_trace (s : Split A B X Y)
    (t : ∀ g, trace (A g) = trace (B g)) (g : G) :
    trace (rest A (X*Y) g) = trace (rest B (Y*X) g) := by
  rw [rest,rest,trace_sub,trace_sub,t,Matrix.mul_assoc,← s.rev.map,
    ← Matrix.mul_assoc,Matrix.trace_mul_cycle]

end Holant.Framework.FiniteAction
