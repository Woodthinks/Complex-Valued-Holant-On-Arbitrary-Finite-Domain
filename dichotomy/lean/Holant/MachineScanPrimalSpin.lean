import Holant.MachineScanObservedSpin
import Holant.MachineScanArrayMove
import Holant.MachineScanExpose

/-! An integral primal and dual in the chosen spin coordinates suffice
to read the original geometric cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli Channel.Filtration Channel.Filtration.ReplayOp Descent
open Transfer
open scoped Classical Kronecker

variable {X Y R I K : Type} [Fintype X] [Fintype Y] [Fintype R] [Fintype I] [Field K]
  [DecidableEq X] [DecidableEq Y] [DecidableEq R]

private theorem hermitian_conj {A : Channel.Op (Pair X)} (u : View ℂ (Pair X)) (hu : u.Isometry)
    (h : Aᴴ = A) : (Controlled.conj u.g A)ᴴ = Controlled.conj u.g A := by
  rw [hu.change,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,h,Matrix.mul_assoc]

private theorem intertwines (u : View ℂ X) (A : Channel.Op (Pair X)) :
    Controlled.conj (u.pair u).g A * (u.g.val ⊗ₖ u.g.val) = (u.g.val ⊗ₖ u.g.val) * A := by
  change (u.pair u).g.val * A * (u.pair u).g.inv * (u.pair u).g.val = (u.pair u).g.val * A
  rw [Matrix.mul_assoc,(u.pair u).g.inv_val,Matrix.mul_one]

private theorem right_factor_iso (u : View ℂ X) (hu : u.Isometry)
    (w : View ℂ R) (hw : w.Isometry) :
    let T := (w.g.val ⊗ₖ u.g.val)ᵀ ⊗ₖ blanks u.g.inv
    T * Tᴴ = 1 := by
  dsimp only
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  have h (U : Matrix (R × X) (R × X) ℂ) : Uᵀᴴ = Uᴴᵀ := by ext; simp
  have first : (w.g.val ⊗ₖ u.g.val)ᵀ * ((w.g.val ⊗ₖ u.g.val)ᵀ)ᴴ = 1 := by
    rw [h,← Matrix.transpose_mul,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      hw.mul,hu.mul,Matrix.one_kronecker_one,Matrix.transpose_one]
  have second : blanks u.g.inv * (blanks u.g.inv)ᴴ = 1 := by
    have iso : u.g.inv * u.g.invᴴ = 1 := by rw [hu,Matrix.conjTranspose_conjTranspose,hu.mul]
    simp only [blanks,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,iso,Matrix.mul_one,Matrix.one_kronecker_one]
  rw [first,second,Matrix.one_kronecker_one]

theorem retained_in_frames (e : X ≃ Y × R) {s : I → Channel.Op X}
    {A B : Channel.Op (Pair X)} (hs : Conditional.Sectors s) (hA : Aᴴ = A) (hB : Bᴴ = B)
    {x : X → ℂ} {v : Place K} {f g : X → v.A} {P : Matrix Y Y v.A}
    {Q₀ A₀ B₀ : Matrix (Pair X) (Pair X) v.A}
    {M : Blocks Y (Pair X)} {c : ℂ} {d n : ℕ} {L : Set ℂ}
    (fam : Spectra.Family n L s (table e A B x s))
    (tests : Spectra.Good (Good v) (Spectra.tests n L))
    (hc : c ≠ 0) (eq : M.rho = c • Center.retain s (table e A B x s))
    (u : View ℂ X) (a : View ℂ Y) (w : View ℂ R)
    (hu : u.Isometry) (ha : a.Isometry) (hw : w.Isometry)
    (split : u.g.val.submatrix e.symm e.symm = a.g.val ⊗ₖ w.g.val)
    (hq : Q₀.map v.A.subtype = Controlled.conj (u.pair u).g (Register.control s s))
    (hα : A₀.map v.A.subtype = Controlled.conj (u.pair u).g A)
    (hβ : B₀.map v.A.subtype = Controlled.conj (u.pair u).g B)
    (hf : v.A.subtype ∘ f = u.g.val *ᵥ x) (hg : v.A.subtype ∘ g = star (u.g.val *ᵥ x))
    (hp : P.map v.A.subtype = Controlled.conj a.g (∑ i, MatchedSpace.block M i))
    (hd : Fintype.card Y ≤ d) (sep : Multiplicity.Distinct K d) :
    ∃ T, Observed d (array e (Q₀.map v.reduce) (A₀.map v.reduce) (B₀.map v.reduce) (v.reduce ∘ f))
        (P.map v.reduce) T ∧
      Along v (Controlled.conj (a.pair a).g (Center.exchangeGate M)) T ∧
      Along v (Controlled.conj (a.pair a).g
        (Register.control (MatchedSpace.block M) (MatchedSpace.block M))) (T * T) := by
  let F := array e Q₀ A₀ B₀ f
  let G := (array e Q₀ᵀ A₀ᵀ B₀ᵀ g)ᵀ
  let Q := Register.control s s
  let F₀ := array e Q A B x
  let U := a.g.val ⊗ₖ (u.g.val ⊗ₖ u.g.val)
  let V := (w.g.val ⊗ₖ u.g.val)ᵀ ⊗ₖ blanks u.g.inv
  have hQ : Qᴴ = Q := by
    simp only [Q,Register.control,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,hs.adj]
  have fv : F.map v.A.subtype = U * F₀ * V := by
    simp only [F,array_map,hq,hα,hβ,hf]
    exact array_move e e u.g.val_inv split (intertwines u Q)
      (intertwines u A) (intertwines u B) x
  have gv : G.map v.A.subtype = (F.map v.A.subtype)ᴴ := by
    have m (H : Matrix (Pair X) (Pair X) v.A) :
        Hᵀ.map v.A.subtype = (H.map v.A.subtype)ᵀ := rfl
    change ((array e Q₀ᵀ A₀ᵀ B₀ᵀ g).map v.A.subtype)ᵀ =
      ((array e Q₀ A₀ B₀ f).map v.A.subtype)ᴴ
    simp only [array_map,m,hq,hα,hβ,hg,hf]
    exact dual e (hermitian_conj _ (hu.pair hu) hQ) (hermitian_conj _ (hu.pair hu) hA)
      (hermitian_conj _ (hu.pair hu) hB)
  have product : Controlled.conj (a.pair (u.pair u)).g (Center.retain s (table e A B x s)) =
      F.map v.A.subtype * G.map v.A.subtype := by
    rw [gv,fv,(ha.pair (hu.pair hu)).change,expand]
    have purifies : F₀ * F₀ᴴ = Center.retain s (table e A B x s) := purified e hs hA hB x
    rw [← purifies,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
    change U * (F₀ * F₀ᴴ) * Uᴴ = (U * F₀ * V) * (Vᴴ * (F₀ᴴ * Uᴴ))
    have inv : V * Vᴴ = 1 := right_factor_iso u hu w hw
    calc
      _ = U * F₀ * ((V * Vᴴ) * (F₀ᴴ * Uᴴ)) := by
        rw [inv,Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨T,read,framed,copy⟩ := Observed.retained_in_view fam tests hc eq a (u.pair u)
    ha (hu.pair hu) product one_ne_zero (by rw [one_smul,gv]) hp hd sep
  exact ⟨T,by simpa only [F,array_map] using read,framed,copy⟩

end Holant.Oracle.Chart.Purify
