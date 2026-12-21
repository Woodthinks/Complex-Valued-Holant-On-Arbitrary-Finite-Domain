import Framework.SplitAlgorithm

/-! For an all-even positive alphabet, a nonscalar member is a strict state-reduction certificate. The two outcomes use the original graph on each noncycle component. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Bond Structure
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
variable (pos : ∀ i, 0 < F.arity i) (even : ∀ i, Even (F.arity i))

def Scalar := ∀ A, Centre F.entry A → ∃ c : ℂ, A=c • (1 : Matrix D D ℂ)

def Drop :=
  ∃ (n : ℕ) (Y : Matrix D (Fin n) ℂ), n<Fintype.card D ∧ Preserves F.entry n Y

include pos even in
theorem exit : Scalar F ∨ Drop F ∨ ∃ k, Split F k := by
  by_cases e : Scalar F
  · exact .inl e
  right
  unfold Scalar at e
  push Not at e
  obtain ⟨A,a,k⟩ := e
  rcases alternatives a k with ⟨N,b,t,z⟩|⟨P,p⟩
  · obtain ⟨n,Y,h,_,u⟩ := descent F.entry N b.symm z t b.slide
    exact .inl ⟨n,Y,h,u⟩
  exact .inr ⟨_,two_way F pos even p⟩

omit [Fintype D] [DecidableEq D] in
theorem cycle_or_branch {V E : Type} (G : Wiring F.arity V E Empty)
    (c : Realification.Connected G) (t : ∀ v, 2 ≤ F.arity (G.label v)) :
    (∀ v, F.arity (G.label v)=2) ∨ Branch G := by
  by_cases k : ∃ v, 3 ≤ F.arity (G.label v)
  · exact .inr ⟨t,k,c⟩
  push Not at k
  exact .inl fun v => by have := t v;have := k v;omega

end Holant.Framework.Sliding
