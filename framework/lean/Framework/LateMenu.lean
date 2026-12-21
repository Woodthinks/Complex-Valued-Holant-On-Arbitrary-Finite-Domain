import Framework.LowerTables
import Framework.Menu

/-! Each pair of letters is an actual binary input. The background includes the two pure powers, so resolving a choice needs no division or pairing convention. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots BinaryFactors
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

abbrev Tag (I : Type) := (Fin 2 → I) ⊕ Option Bool
def width (n : ℕ) : Tag I → ℕ
  | .inl _ => 2
  | .inr _ => n

def value (n : ℕ) (new : Bool) : (j : Tag I) → (Fin (width n j) → D) → ℂ
  | .inl p => S.word p
  | .inr (some false) => base (S := S) a.u
  | .inr (some true) => base (S := S) a.v
  | .inr none => if new then a.high (Fin n) else base (S := S) a.u

def Integral (S : Letters D I) := ∀ d i, IsAlgebraic ℚ (S.U d i)
variable (ok : Integral S) (n : ℕ)
include ok

omit [DecidableEq D] [DecidableEq I] in
theorem word_alg {B : Type} [Fintype B] (t : B → I) (x) : IsAlgebraic ℚ (S.word t x) :=
  (IsIntegral.prod _ (fun _ _ => (ok _ _).isIntegral)).isAlgebraic

omit [DecidableEq D] [DecidableEq I] in
theorem values (b) (i) (z) : IsAlgebraic ℚ (a.value n b i z) := by
  rcases i with i|(_|(_|_))
  · exact word_alg ok i z
  · cases b
    · exact word_alg ok (fun _ : Fin n => a.u) z
    · exact (word_alg ok (fun _ : Fin n => a.u) z).add (word_alg ok (fun _ : Fin n => a.v) z)
  · exact word_alg ok (fun _ : Fin n => a.u) z
  · exact word_alg ok (fun _ : Fin n => a.v) z

def menu (ok : Integral S) (n : ℕ) (b : Bool) : Menu D (Tag I) :=
  ⟨width n,a.value n b,a.values ok n b⟩

abbrev lang (ok : Integral S) (n : ℕ) (b : Bool) := (a.menu ok n b).alphabet

omit [DecidableEq I] in
theorem span (b : Bool) : Spaces.on (a.lang ok n b) (Fin 2)=⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← S.expand f]
  apply Submodule.sum_mem
  intro x _
  exact Submodule.smul_mem _ _ ((a.menu ok n b).included (.inl x))

theorem allows (i : (a.lang ok n true).Label) :
    a.Allows (a.lang ok n false) n ((a.lang ok n true).table i) := by
  let U := a.menu ok n false
  rcases i with _|i
  · exact .old (present U.alphabet none) a.wire
  change a.Allows U.alphabet n (a.value n true ((Fintype.equivFin (Tag I)).symm i))
  generalize (Fintype.equivFin (Tag I)).symm i=t
  rcases t with x|(_|(_|_))
  · exact .old (U.available (.inl x)) (a.pure _)
  · exact .new (U.available (.inr (some false))) (U.available (.inr (some true)))
  · exact .old (U.available (.inr (some false))) (a.pure _)
  · exact .old (U.available (.inr (some true))) (a.pure _)

omit [DecidableEq I] in
theorem recover (i : (a.lang ok n false).Label) :
    Available (a.lang ok n true) ((a.lang ok n false).table i) := by
  let U := a.menu ok n true
  rcases i with _|i
  · exact present U.alphabet none
  change Available U.alphabet (a.value n false ((Fintype.equivFin (Tag I)).symm i))
  generalize (Fintype.equivFin (Tag I)).symm i=t
  rcases t with x|(_|(_|_))
  · exact U.available (.inl x)
  · exact U.available (.inr (some false))
  · exact U.available (.inr (some false))
  · exact U.available (.inr (some true))

omit [DecidableEq D] [DecidableEq I] in
theorem factors (i) : Factored ((a.lang ok n false).entry i) := by
  apply Menu.factors
  rintro (x|(_|(_|_)))
  · exact factor_product (fun i d => S.U d (x i))
  · exact factor_product (fun (_ : Fin n) d => S.U d a.u)
  · exact factor_product (fun (_ : Fin n) d => S.U d a.u)
  · exact factor_product (fun (_ : Fin n) d => S.U d a.v)

end Holant.Framework.Late.Axis
