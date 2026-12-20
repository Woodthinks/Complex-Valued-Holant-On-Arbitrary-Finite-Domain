import Holant.ResidueIntrinsicWords

/-! Algebraic hypotheses on an auxiliary word basis.  The algorithm
does not receive the basis or the dual vector. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}


def Scalar {Y : Type} [DecidableEq Y] (A : Matrix Y Y k) : Prop :=
  ∃ c : k,A = c • (1 : Matrix Y Y k)

structure Letters (D J : I → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (J i)] (k : Type) [Field k] (free : I → Prop) where
  id₀ : ∀ i,J i
  U : ∀ i,J i → EndAt D k i
  V : ∀ i,J i → EndAt D k i
  unit : ∀ i,U i (id₀ i) = 1
  reverseUnit : ∀ i,V i (id₀ i) = 1
  inverse : ∀ i a,V i a * U i a = 1
  span : ∀ i,free i → ∀ A : EndAt D k i,∃ r : J i → k,A = ∑ b,r b • U i b
  distinct : ∀ i,free i → ∀ a b,Scalar (V i a * U i b) → a = b
  legal : ∀ i,EndAt D k i → Prop
  identity : ∀ i,legal i 1
  forward : ∀ i,free i → ∀ a,legal i (U i a)
  backward : ∀ i,free i → ∀ a,legal i (V i a)
  multiply : ∀ i A B,legal i A → legal i B → legal i (A * B)

variable {free : I → Prop} (L : Letters D J k free)

namespace Letters

def Valid (A : ∀ i,EndAt D k i) : Prop := ∀ i,L.legal i (A i)

def Line (j : I) (A : EndAt D k j) : Prop := ∃ a,Related (k := k) A (L.U j a)

def BasisWord (s : Finset I) (w : Choice L.id₀ s) := supply L.id₀ L.U w

def BackWord (s : Finset I) (w : Choice L.id₀ s) := supply L.id₀ L.V w

omit [Fintype I] in
theorem atom_valid (hj : free j) (a : J j) : L.Valid (single j (L.U j a)) := by
  intro i
  by_cases eq : i = j
  · subst i; rw [single_here]; exact L.forward j hj a
  rw [single_else _ eq]; exact L.identity _

omit [Fintype I] in
theorem inverse_valid (hj : free j) (a : J j) : L.Valid (single j (L.V j a)) := by
  intro i
  by_cases eq : i = j
  · subst i; rw [single_here]; exact L.backward j hj a
  rw [single_else _ eq]; exact L.identity _

omit [Fintype I] in
theorem word_valid (hs : ∀ i ∈ s,free i) (w : Choice L.id₀ s) :
    L.Valid (L.BasisWord s w) := by
  intro i
  by_cases hi : i ∈ s
  · exact L.forward _ (hs i hi) _
  rw [BasisWord,supply_else _ _ L.unit w _ hi]
  exact L.identity _

omit [Fintype I] in
theorem back_valid (hs : ∀ i ∈ s,free i) (w : Choice L.id₀ s) :
    L.Valid (L.BackWord s w) := by
  intro i
  by_cases hi : i ∈ s
  · exact L.backward _ (hs i hi) _
  rw [BackWord,supply_else _ _ L.reverseUnit w _ hi]
  exact L.identity _

omit [Fintype I] [DecidableEq I] in
theorem valid_mul {A B : ∀ i,EndAt D k i} (ha : L.Valid A) (hb : L.Valid B) :
    L.Valid (fun i => A i * B i) := fun i => L.multiply _ _ _ (ha i) (hb i)

end Letters

structure TraceLaws (x y : (∀ i,D i) → k) where
  mass : y ⬝ᵥ x = 1
  product : ∀ A,L.Valid A → Follows x y (Weyl.kron A)

namespace TraceLaws
variable {L} {x y : (∀ i,D i) → k}

def Rigid (_T : TraceLaws L x y) (s : Finset I) : Prop :=
  ∀ A,L.Valid A → (∀ i,i ∉ s → A i = 1) → y ⬝ᵥ (Weyl.kron A *ᵥ x) ≠ 0 → ∀ i,Scalar (A i)

end TraceLaws

end Holant.Oracle.Chart.Intrinsic
