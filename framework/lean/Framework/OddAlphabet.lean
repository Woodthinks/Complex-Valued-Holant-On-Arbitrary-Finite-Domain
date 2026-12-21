import Framework.FilledMenu

/-! The signed padded menu for every number of target states at least twice the source size plus two. No primeness assumption is needed for the arity construction. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Structure SignLayer

open scoped ComplexConjugate
variable {D Q R : Type} [Fintype D] [Fintype Q] [Fintype R] [DecidableEq D] [DecidableEq R]
variable (F : Alphabet D) (p : ℕ) (e : Index (Option D) R ≃ Q)

abbrev menu := Filling.menu F (Plans.blanks p F.degree)
abbrev target := alphabet e (menu F p)

theorem cardinal : (target F p e).count=F.count+2 := by
  change Fintype.card (Tags F)=F.count+2
  simp only [Tags,Alphabet.Label,Fintype.card_option,Fintype.card_fin]

theorem designated (a : 0<p) (k : Odd p) [Nonempty D] (h : ∀ i, F.entry i≠0)
    (i : Fin (target F p e).count) :
    0<(target F p e).arity i ∧ Odd ((target F p e).arity i) ∧
      (target F p e).arity i ≡ p [MOD 2*p] ∧ Indecomposable ((target F p e).entry i) := by
  let n := Plans.degree F.degree ((order F).symm i)
  have b : 0<(menu F p).arity i := Nat.add_pos_right n (positive a n)
  exact ⟨b,odd a k n,congruent a n,input e _ _ b (Filling.menu_nonzero F _ h i)⟩

theorem preserves_real (h : ∀ i x, conj (F.entry i x)=F.entry i x) (i : Fin (target F p e).count) (x) :
    conj ((target F p e).entry i x)=(target F p e).entry i x := Filling.preserves_real F (Plans.blanks p F.degree) e h i x

theorem unary [DecidableEq Q] (a : 1<p) {B : Type} [Fintype B] [Unique B]
    (G : Diagram (target F p e) B) : G.eval=0 :=
  no_unary e _ p a (fun i => divides (Nat.lt_trans Nat.zero_lt_one a)
    (Plans.degree F.degree ((order F).symm i))) G

abbrev Rest (D Q : Type) [Fintype D] [Fintype Q] := Fin (Fintype.card Q-(2*Fintype.card D+2))

def coordinates (h : 2*Fintype.card D+2 ≤ Fintype.card Q) :
    Index (Option D) (Rest D Q) ≃ Q := Fintype.equivOfCardEq (by
  simp only [Index,Rest,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin]
  omega)

end Holant.Framework.OddLift
