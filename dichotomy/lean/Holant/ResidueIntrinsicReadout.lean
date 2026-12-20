import Holant.ResidueIntrinsicEquality
import Holant.MachineFibreSeedProjector

/-! Transporting both directions of the projected-line criterion
through a slot reindexing and a change of finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

namespace Gauge

variable {J₀ J : Type} [Field J₀] [Fintype J₀] [Field J] [Fintype J]
  [Algebra J₀ J] [Algebra J₀ Ω] [IsAlgClosed Ω]
  {θ : J →+* Ω} {x : (∀ i,D i) → Ω} {f : (∀ k,E k) → J}
  {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x (θ ∘ f) free valid number letter word U V)


theorem readout_exact {m : ℕ}
    {line : ∀ i,Matrix (D i × D i) (D i × D i) Ω → Prop}
    (exactness : ExactLines x free line m)
    (one : 1 ≤ m) (fixed : ∀ z,(θ ∘ f) z ^ Fintype.card J₀ = (θ ∘ f) z)
    (degree : m.factorial ∣ Module.finrank J₀ J)
    (units : ∀ k,valid k → (Fintype.card (E k) : Ω) ≠ 0)
    {i : I} (hi : free i) {j : L} (eq : number i = j)
    {Y : Type} [Fintype Y]
    (A : Matrix Y (E j × E j) J) (B : Matrix (E j × E j) Y J) (M : Matrix Y Y J) :
    let e := Equiv.cast (congrArg E eq)
    let r := e.symm.prodCongr e.symm
    Readout f j valid A B M ↔ ∃ P,line i P ∧
      A.map θ * (h.lineMap i P).submatrix r r * B.map θ = M.map θ := by
  subst j
  have both := h.descended_projected exactness.faithful exactness.invertible exactness.packets
    one exactness.words fixed degree units hi
  change Readout f (number i) valid A B M ↔ ∃ P,line i P ∧
    A.map θ * h.lineMap i P * B.map θ = M.map θ
  constructor
  · rintro ⟨H,p,rfl⟩
    obtain ⟨P,lineP,out⟩ := (both.1 H).mp p
    exact ⟨P,(exactness.exact_iff i hi P).mp lineP,by rw [out,Matrix.map_mul,Matrix.map_mul]⟩
  rintro ⟨P,lineP,found⟩
  obtain ⟨H,out,p⟩ := both.2 P ((exactness.exact_iff i hi P).mpr lineP)
  refine ⟨H,p,?_⟩
  have same : (A * H * B).map θ = M.map θ := by rw [Matrix.map_mul,Matrix.map_mul,out,found]
  ext a b
  exact θ.injective (congrArg (fun N => N a b) same)

end Gauge
end Holant.Oracle.Chart.Seed
