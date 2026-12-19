import Holant.SixCycle

/-! All three exchanges can be recovered from the original diagram.
The dual of the whole placement is the third placement. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]

open Cook.Directed

variable {C D : Type} {P : Placement C D X} {Q : Placement C D Y}
    {G : Op (X × Y)} {R : Rules C D}

theorem Rules.zx (hg : G ∈ R.atPort (P.pair Q)) :
    cycle G * (cycle G)ᴴ ∈ R.atPort ((P.pair Q).dual.pair P) := by
  have h := R.move (Rules.swap_order (P.pair Q).dual (P.pair Q)) (R.density hg)
  have hm := R.move (Rules.assoc_order (P.pair Q).dual P Q) h
  exact R.trace hm

abbrev On (R : Rules C D) (P : Placement C D X) (Q : Placement C D Y)
    (T : Triangle X Y (X × Y) a b c) : Prop := T.ket ∈ R.atPort (P.pair Q)

variable {T : Triangle X Y (X × Y) a b c}

theorem On.exchanges (ht : On R P Q T) (hp : R.powers) :
    exchange a b T.xf.val ∈ R.atPort (P.pair P) ∧
    exchange a c T.yf.val ∈ R.atPort (Q.pair Q) ∧
    exchange b c T.zf.val ∈ R.atPort ((P.pair Q).dual.pair (P.pair Q).dual) := by
  have h := R.mul ht (R.adj ht)
  rw [T.ket_gram] at h
  have hy := R.move (Rules.swap_order Q P) h
  rw [T.ket_yx] at hy
  have hz := R.zx ht
  rw [T.ket_zx] at hz
  exact ⟨Rules.extract hp (M := T.xy) h,Rules.extract hp (M := T.yx) hy,
    Rules.extract hp (M := T.zx) hz⟩

def Aligned (T W : Triangle X Y Z a b c) :=
  Rectangular (W.xf.valᴴ * T.xf.val) ∧ Rectangular (W.yf.valᴴ * T.yf.val) ∧
  Rectangular (W.zf.valᴴ * T.zf.val)

theorem Rules.aligned (h : R.tests) (hp : R.powers) (P : Placement C D X) (Q : Placement C D Y)
    (a b c : Fin n → ℕ) :
    ∃ (J : Type) (_ : Fintype J) (g : Triangle X Y (X × Y) a b c → J),
      ∀ T W, g T = g W → On R P Q T → On R P Q W → Aligned T W := by
  by_cases hh : Nonempty (Triangle X Y (X × Y) a b c)
  · obtain ⟨T⟩ := hh
    let e := fun i => Classical.choice (Blocks.inhabited_index (T.A i))
    let f := fun i => Classical.choice (Blocks.inhabited_index (T.B i))
    let k := fun i => Classical.choice (Blocks.inhabited_index (T.C i))
    obtain ⟨u,r,hr⟩ := Rules.palette h hp P e f
    obtain ⟨v,s,hs⟩ := Rules.palette h hp Q e k
    obtain ⟨w,t,ht⟩ := Rules.palette h hp (P.pair Q).dual f k
    refine ⟨Fin u × Fin v × Fin w,inferInstance,fun U => (r U.xf,s U.yf,t U.zf),?_⟩
    intro A B hg ha hb
    obtain ⟨h₁,h₂,h₃⟩ := ha.exchanges hp
    obtain ⟨k₁,k₂,k₃⟩ := hb.exchanges hp
    obtain ⟨hx,hy,hz⟩ := (show r B.xf = r A.xf ∧ s B.yf = s A.yf ∧ t B.zf = t A.zf from
      by simpa using hg.symm)
    exact ⟨hr _ _ hx k₁ h₁,hs _ _ hy k₂ h₂,ht _ _ hz k₃ h₃⟩
  exact ⟨Unit,inferInstance,fun _ => (),fun T => (hh ⟨T⟩).elim⟩

end Holant.Six
