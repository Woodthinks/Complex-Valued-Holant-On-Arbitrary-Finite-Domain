import Framework.PathNetwork

/-! Generating a projective monoid by words, with transposes and arbitrary scalar multiples. No inverses or addition of transfer matrices are postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Paths
open Matrix Structure

structure Menu (D : Type) where
  n : ℕ
  M : Fin n → Matrix D D ℂ
  algebraic : ∀ i x y, IsAlgebraic ℚ (M i x y)

variable {D : Type} [Fintype D] [DecidableEq D]

def directions (S : Family D) : Family D where
  carrier := {T | ∃ M ∈ S, ∃ c : ℂ, T=c • M}
  one_mem' := ⟨1,S.one_mem,1,(one_smul _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨M,m,c,rfl⟩ ⟨N,n,b,rfl⟩
    exact ⟨M*N,S.mul_mem m n,c*b,by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩

theorem closed (S : Family D) : directions (directions S)=directions S := by
  ext T
  constructor
  · rintro ⟨_,⟨M,m,c,rfl⟩,b,rfl⟩
    exact ⟨M,m,b*c,smul_smul _ _ _⟩
  exact fun h => ⟨_,h,1,(one_smul ℂ T).symm⟩

theorem reverse {S : Family D} (r : Reversible S) : Reversible (directions S) := by
  rintro _ ⟨M,m,c,rfl⟩
  exact ⟨_,r _ m,_,transpose_smul _ _⟩

def binary (F : Alphabet D) : Family D := directions (ordinaryMonoid F)

theorem mem_binary {F : Alphabet D} {T} :
    T ∈ binary F ↔ ∃ G : Diagram F Bool, ∃ c : ℂ, T=c • bend G := by
  constructor
  · rintro ⟨_,⟨G,rfl⟩,c,rfl⟩
    exact ⟨G,c,rfl⟩
  rintro ⟨G,c,rfl⟩
  exact ⟨_,⟨G,rfl⟩,c,rfl⟩

theorem binary_reverse (F : Alphabet D) : Reversible (binary F) :=
  reverse fun _ h => ordinary_transpose h

def pins : Fin 2 ≃ Bool where
  toFun i := decide (i=1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

namespace Menu
variable (G : Menu D)

def words : Family D := Submonoid.closure (Set.range G.M ∪ Set.range (fun i => (G.M i)ᵀ))

theorem gen (i) : G.M i ∈ G.words := Submonoid.subset_closure (.inl ⟨i,rfl⟩)

theorem rev : Reversible G.words := by
  intro M h
  induction h using Submonoid.closure_induction with
  | mem M m =>
    rcases m with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact Submonoid.subset_closure (.inr ⟨i,rfl⟩)
    rw [transpose_transpose]
    exact G.gen _
  | one => rw [transpose_one]; exact G.words.one_mem
  | mul M N _ _ u v => rw [transpose_mul]; exact G.words.mul_mem v u

theorem into {S : Family D} (r : Reversible S) (h : ∀ i, G.M i ∈ S) : G.words ≤ S := by
  apply Submonoid.closure_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact h i
  exact r _ (h i)

def plain : Alphabet D where
  count := G.n
  arity _ := 2
  entry i x := G.M i (x 0) (x 1)
  algebraic i x := G.algebraic i (x 0) (x 1)

theorem section_binary : binary G.plain=directions G.words := by
  have t := G.into (S := ordinaryMonoid G.plain) (fun _ h => ordinary_transpose h)
    (fun i => ⟨singleDiagram G.plain i pins,by
      ext x y; exact singleDiagram_eval G.plain i pins (fun b => if b then y else x)⟩)
  ext M
  constructor
  · rw [mem_binary]
    rintro ⟨A,c,rfl⟩
    obtain ⟨N,m,a,e⟩ := ((Tile.diagram A G.rev (fun i => Tile.two (G.gen i))).binary G.rev)
    refine ⟨_,m,c*a,?_⟩
    rw [mul_smul]
    exact congrArg (c • ·) (by ext x y; exact e (fun b => if b then y else x))
  rintro ⟨N,m,c,rfl⟩
  exact ⟨_,t m,c,rfl⟩

end Menu

end Holant.Framework.Paths
