import Framework.BudgetWords
import Framework.Ambiguity

/-! Projection on each paired-wire letter uses the finite menu of
ordinary Weyl macros. The menu can be fixed before testing the charges. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework
open Matrix Structure Letters Spaces Charge
variable {D I A : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem Cost.detect [Fintype I] [Fintype A] [DecidableEq A] {S : Letters (D × D) I}
    {free : Set (Diagram F Bool)} {n : ℕ} {x : A → I}
    {f : Table (D × D) A} (m : f ∈ Cost.layer free n A)
    (z : S.read x f ≠ 0) :
    ∃ G : Diagram F A, Cost F free G n ∧ S.read x (Cost.twin G) ≠ 0 := by
  by_contra! k
  apply z
  have h : Cost.layer free n A ≤ LinearMap.ker (S.read x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G,m,rfl⟩
    exact LinearMap.mem_ker.mpr (k G m)
  exact LinearMap.mem_ker.mp (h m)

namespace Weyl
variable [Field D] {ψ : AddChar D ℂ} {h : ψ.IsPrimitive}
variable {g : D × D → Diagram F Bool}

def Menu (ψ : AddChar D ℂ) (g : D × D → Diagram F Bool) :=
  ∀ i, ∃ z : ℂ, z ≠ 0 ∧ bend (g i)=z • W ψ i.1 i.2

theorem select (p : (system h).Supplied (bend (F := F))) :
    ∃ g : D × D → Diagram F Bool, Menu ψ g := by
  choose g z n e using p
  exact ⟨g,fun i => ⟨z i,n i,e i⟩⟩

theorem Menu.paid (p : Menu ψ g) (h : ψ.IsPrimitive)
    {M : Matrix (D × D) (D × D) ℂ} (m : M ∈ (system h).diagonalSpace) :
    asTensor M ∈ Cost.layer (Set.range g) 0 _ := by
  have sub : (system h).diagonalSpace ≤ (Cost.layer (Set.range g) 0 _).comap asTensor := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨z,k,t⟩ := p i
    change bend (g i)=z • (system h).L i at t
    have e : asTensor (sharp (bend (g i))) = Cost.twin (g i) := by
      rw [← Twin.bend_eq]
      funext x
      apply congrArg (Twin.duplicate F (g i)).eval
      funext a;cases a <;> rfl
    have u := Cost.member (Cost.supplied (F := F) (Set.mem_range_self (f := g) i))
    rw [← e,t,sharp_scale,map_smul] at u
    exact ((Cost.layer _ _ _).smul_mem_iff
      (mul_ne_zero k (by simpa using k : (starRingEnd ℂ) z ≠ 0))).mp u
  exact sub m

theorem Menu.free (p : Menu ψ g) (h : ψ.IsPrimitive) :
    (systemLetters h).Free (Set.range g) := by
  let S := systemLetters h
  intro i
  have t := p.paid h (show S.diagMap (Pi.single i 1) ∈ (system h).diagonalSpace by
    rw [diagonal_span];exact LinearMap.mem_range_self _ _)
  have r : asTensor (S.diagMap (Pi.single i 1)) =
      (S.w i)⁻¹ • S.word (fun j : Bool => if j then S.τ i else i) := by
    funext x
    change S.diagMap (Pi.single i 1) _ _ = _
    rw [S.line_matrix]
    simp [Letters.V,Letters.word,mul_comm,mul_left_comm]
  rw [r] at t
  exact ((Cost.layer _ _ _).smul_mem_iff (inv_ne_zero (S.nz _))).mp t

end Weyl
end Holant.Framework
