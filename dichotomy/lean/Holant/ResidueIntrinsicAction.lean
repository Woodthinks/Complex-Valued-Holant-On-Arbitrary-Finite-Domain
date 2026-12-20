import Holant.ResidueIntrinsicCoefficients

/-! The same integral row realizes the action and all of its nonzero
matrix coefficients after specialization. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}

namespace Coefficients
variable (R : Coefficients ν f C)
  {M N : ∀ i,EndAt D ν.A i} {P Q : ∀ i,Op (D i)}

def acts (ν : Place K) (C : ∀ i,Op (D i)) (M : ∀ i,EndAt D ν.A i)
    (P : ∀ i,Op (D i)) : Prop := ∀ i,(M i).map ν.A.subtype * C i = C i * P i

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem action (a : acts ν C M P) :
    (word M).map ν.A.subtype * Weyl.kron C = Weyl.kron C * Weyl.kron P := by
  rw [word_map,Weyl.kron_mul,Weyl.kron_mul,funext a]

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem reduced (R : Coefficients ν f C) (M : ∀ i,EndAt D ν.A i) :
    ν.reduce ∘ (word M *ᵥ R.primal) =
      Weyl.kron (fun i => (M i).map ν.reduce) *ᵥ R.x := by
  rw [Follows.act,word_map]
  rfl

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem original (a : acts ν C M P) {c : ℂ}
    (eq : ν.A.subtype ∘ R.primal = c • (Weyl.kron C *ᵥ f)) :
    ν.A.subtype ∘ (word M *ᵥ R.primal) =
      c • (Weyl.kron C *ᵥ (Weyl.kron P *ᵥ f)) := by
  rw [Follows.act,eq,Matrix.mulVec_smul,Matrix.mulVec_mulVec,action a,Matrix.mulVec_mulVec]

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem mixed (a : acts ν C M P)
    (nz : R.y ⬝ᵥ (Weyl.kron (fun i => (M i).map ν.reduce) *ᵥ R.x) ≠ 0) :
    star f ⬝ᵥ (Weyl.kron P *ᵥ f) ≠ 0 := by
  intro zero
  obtain ⟨c,eq⟩ := R.source
  obtain ⟨d,paired⟩ := R.pair
  have van : R.dual ⬝ᵥ (word M *ᵥ R.primal) = 0 := by
    apply ν.A.subtype_injective
    rw [Follows.read,R.original a eq,dotProduct_smul,paired,zero,mul_zero,smul_zero,map_zero]
  apply nz
  rw [← R.reduced,y,smul_dotProduct,← Follows.read,van,map_zero,smul_zero]

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem specialize (a : acts ν C M P) (test : Follows f (star f) (Weyl.kron P)) :
    Follows R.x R.y (Weyl.kron (fun i => (M i).map ν.reduce)) := by
  intro nz
  obtain ⟨c,eq⟩ := R.source
  have p := test (R.mixed a nz)
  let d := star f ⬝ᵥ (Weyl.kron P *ᵥ f)
  have rel : ν.A.subtype ∘ (word M *ᵥ R.primal) = d • (ν.A.subtype ∘ R.primal) := by
    rw [R.original a eq,p,Matrix.mulVec_smul,eq,smul_comm]
  obtain ⟨s,hs⟩ := residual_scale ν d rel R.live
  rw [R.reduced] at hs
  change _ = s • R.x at hs
  rw [hs,dotProduct_smul,R.normalized,smul_eq_mul,mul_one]

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem transport (a : acts ν C M P) (b : acts ν C N Q)
    (rel : Related (k := ℂ) (Weyl.kron P *ᵥ f) (Weyl.kron Q *ᵥ f))
    (left : Weyl.kron (fun i => (M i).map ν.reduce) *ᵥ R.x ≠ 0)
    (right : Weyl.kron (fun i => (N i).map ν.reduce) *ᵥ R.x ≠ 0) :
    Related (k := K) (Weyl.kron (fun i => (M i).map ν.reduce) *ᵥ R.x)
      (Weyl.kron (fun i => (N i).map ν.reduce) *ᵥ R.x) := by
  obtain ⟨c,eq⟩ := R.source
  obtain ⟨d,_,ed⟩ := rel
  have h : ν.A.subtype ∘ (word M *ᵥ R.primal) = d • (ν.A.subtype ∘ (word N *ᵥ R.primal)) := by
    rw [R.original a eq,R.original b eq,ed,Matrix.mulVec_smul,smul_comm]
  rw [← R.reduced] at right
  obtain ⟨s,hs⟩ := residual_scale ν d h right
  rw [R.reduced,R.reduced] at hs
  exact ⟨s,fun e => left (hs.trans (by rw [e,zero_smul])),hs⟩

end Coefficients

end Holant.Pauli.Change
