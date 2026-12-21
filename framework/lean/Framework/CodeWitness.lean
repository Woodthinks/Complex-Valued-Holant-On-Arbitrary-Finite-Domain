import Framework.CodeLength

/-! A bounded ordinary counterexample to Weyl closure. Every added
macro comes from one fixed choice of the supplied Weyl diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace Holant.Framework.Weyl
open Charge BinaryCode Structure Letters Module
variable {D : Type} [Field D] [Fintype D] [DecidableEq D] [CharP D 2]
variable {F : Alphabet D} {ψ : AddChar D ℂ} {g : D × D → Diagram F Bool}

theorem Menu.extract (p : Menu ψ g) (h : ψ.IsPrimitive) {s t : D × D}
    (n : s ≠ t) (k : bits {s,t} ∈ parityCode ψ F) :
    ∃ (G : Diagram F Bool) (m : ℕ), Cost F (Set.range g) G m ∧
      m ≤ finrank K (parityCode ψ F) ∧
      (systemLetters h).coords (sharp (bend G)) s t ≠ 0 := by
  let S := systemLetters h
  obtain ⟨m,b,A,_,x,a,u⟩ := p.short h k
  have e : total S.τ x=total S.τ (S.ends s t) := by
    rw [S.difference]
    change total mate x=letter mate s-letter mate t
    rw [two_letters n]
    exact Prod.ext (zeroth x) u
  have z := (p.free h).shift a e
  obtain ⟨G,c,w⟩ := Cost.detect z
    (show S.read (S.ends s t) (S.word (S.ends s t)) ≠ 0 by rw [delta];simp)
  refine ⟨G,m,c,b,?_⟩
  rw [← Twin.bend_eq,S.read_bend]
  exact mul_ne_zero (S.nz _) w

theorem short_witness (h : ψ.IsPrimitive) (p : (system h).Supplied (bend (F := F))) :
    ∃ g : D × D → Diagram F Bool, Menu ψ g ∧ ∀ s t, s ≠ t →
      bits {s,t} ∈ parityCode ψ F →
        ∃ (G : Diagram F Bool) (m : ℕ), Cost F (Set.range g) G m ∧
          m ≤ finrank K (parityCode ψ F) ∧ m ≤ Fintype.card D^2 ∧
          bend G ≠ 0 ∧ ∀ (a b : D) (c : ℂ), bend G ≠ c • W ψ a b := by
  obtain ⟨g,k⟩ := select p
  refine ⟨g,k,fun s t n v => ?_⟩
  obtain ⟨G,m,z,b,r⟩ := k.extract h n v
  have c := Submodule.finrank_le (parityCode ψ F)
  rw [finrank_pi,Fintype.card_prod,← sq] at c
  have bad : ∀ (a b : D) (c : ℂ), bend G ≠ c • W ψ a b := by
    intro a b c u
    have q := ((system h).sharp_membership (bend G)).mpr ⟨(a,b),c,u⟩
    rw [diagonal_span] at q
    exact r (((systemLetters h).range_iff _).mp q _ _ n)
  exact ⟨G,m,z,b,b.trans c,fun t => bad 0 0 0 (by rw [t,zero_smul]),bad⟩

end Holant.Framework.Weyl
