import Holant.MachineScanExpose

/-! The observation computed from the ket agrees with the retained
cut, even when adjoints are unavailable in the field of computation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [Field K]


open Descent Transfer Channel.Filtration ReplayOp Slot.Spread

variable [Fintype R] [Fintype Y] [DecidableEq Y]
  {v : Place K} {d n : ℕ} {c : ℂ} {L : Set ℂ}
  {S : I → Channel.Op X} {A B : Channel.Op (Pair X)}
  {x : X → ℂ} {f g : X → v.A} {P : Matrix Y Y K}
  {W U V : Matrix (Pair X) (Pair X) K}
  {M : Blocks Y (Pair X)}

def table (e : X ≃ Y × R) (A B : Channel.Op (Pair X)) (x : X → ℂ)
    (S : I → Channel.Op X) (i : I) :=
  observe e (state A B (S i) (vecMulVec (S i *ᵥ x) (star (S i *ᵥ x))))

theorem retained (e : X ≃ Y × R)
    (h : Conditional.Sectors S) (a : Aᴴ = A) (b : Bᴴ = B)
    (q : Along v (Register.control S S) W) (u : Along v A U) (w : Along v B V)
    (hf : v.A.subtype ∘ f = x) (hg : v.A.subtype ∘ g = star x)
    (hp : Along v (∑ i, MatchedSpace.block M i) P)
    (fam : Spectra.Family n L S (table e A B x S))
    (tests : Spectra.Good (Good v) (Spectra.tests n L))
    (hc : c ≠ 0) (eq : M.rho = c • Center.retain S (table e A B x S))
    (hd : Fintype.card Y ≤ d) (sep : Multiplicity.Distinct K d) :
    ∃ D, Observed d (array e W U V (v.reduce ∘ f)) P D ∧
      Along v (Center.exchangeGate M) D ∧
      Along v (Register.control (MatchedSpace.block M) (MatchedSpace.block M)) (D * D) := by
  obtain ⟨Q,Q₁,Q₂⟩ := q
  obtain ⟨A',A₁,A₂⟩ := u
  obtain ⟨B',B₁,B₂⟩ := w
  obtain ⟨P',P₁,P₂⟩ := hp
  let F := array e Q A' B' f
  let G := (array e Qᵀ A'ᵀ B'ᵀ g)ᵀ
  have φ : F.map v.A.subtype = array e (Register.control S S) A B x := by
    simp only [F,array_map,Q₁,A₁,B₁,hf]
  have ρ : F.map v.reduce = array e W U V (v.reduce ∘ f) := by
    simp only [F,array_map,Q₂,A₂,B₂]
  have z : (Register.control S S)ᴴ = Register.control S S := by
    simp only [Register.control,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,h.adj]
  have ψ : G.map v.A.subtype = (F.map v.A.subtype)ᴴ := by
    have m (H : Matrix (Pair X) (Pair X) v.A) :
        Hᵀ.map v.A.subtype = (H.map v.A.subtype)ᵀ := rfl
    rw [φ,← dual e z a b]
    change ((array e Qᵀ A'ᵀ B'ᵀ g).map v.A.subtype)ᵀ = _
    rw [array_map,m,m,m,Q₁,A₁,B₁,hg]
  have l : Center.retain S (table e A B x S) = F.map v.A.subtype * G.map v.A.subtype := by
    rw [ψ,φ,purified e h a b]
    rfl
  rw [← ρ,← P₂]
  exact Observed.retained fam tests hc eq l one_ne_zero (by rw [one_smul,ψ]) P₁ hd sep

end Holant.Oracle.Chart.Purify
