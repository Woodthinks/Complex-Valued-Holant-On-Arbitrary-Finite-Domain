import Holant.ChannelFlagBound

/-!
# A common frame respecting a family of block projections

If all conjugated block projections preserve the filtration then a
single triangular change splits the flag along their images. We take
the diagonal blocks in a Bruhat factorization and verify this one
column at a time.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}


variable {T : Type} [DecidableEq T] (p : X → T)
def projector (K : Type) [Field K] (p : X → T) (t : T) : Matrix X X K :=
  Matrix.diagonal (fun i => if p i = t then 1 else 0)

def Separated (u : X → ℝ) (g : (Matrix X X K)ˣ) :=
  ∀ t, Down u u (conj g (projector K p t))

def InBlocks (g : (Matrix X X K)ˣ) :=
  (∀ i j, g.val i j ≠ 0 → p i = p j) ∧ (∀ i j, g.inv i j ≠ 0 → p i = p j)

variable {a b z : X → ℝ} {g L R : (Matrix X X K)ˣ}

omit [DecidableEq T] in
theorem core_blocks (he : ∀ i j, z i = z j ↔ p i = p j)
    (hr : Triangular.Iso z z R) : InBlocks p hr.core :=
  ⟨fun i j h => (he i j).mp (Triangular.cut_same h),
    fun i j h => (he i j).mp (Triangular.cut_same h)⟩

theorem keep_column (he : ∀ i j, z i = z j ↔ p i = p j)
    (hr : Triangular.Iso z z R) (eg : g = L*R) (i j : X) :
    (g.val * hr.core.inv) i j =
    (conj g (projector K p (p j)) * L.val) i j := by
  have e : g.inv * L.val = R.inv := by
    rw [eg]
    change R.inv * L.inv * L.val = R.inv
    rw [mul_assoc,L.inv_val,mul_one]
  rw [conj,mul_assoc _ g.inv,e,mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [projector,diagonal_mul]
  change g.val i k * Triangular.cut z z R.inv k j = _
  by_cases h : p k = p j <;> simp [Triangular.cut,he,h]

theorem separate [Fintype T] (hs : Separated p b g) :
    ∃ (a : X → ℝ) (q : (Matrix X X K)ˣ), InBlocks p q ∧ Triangular.Iso a b (g*q⁻¹) := by
  let z := fun i => ((Fintype.equivFin T (p i)).val : ℝ)
  have he (i j : X) : z i = z j ↔ p i = p j := by
    dsimp only [z]
    rw [Nat.cast_inj,← Fin.ext_iff,(Fintype.equivFin T).injective.eq_iff]
  obtain ⟨a,L,R,hg,hl,hr⟩ := Triangular.bruhat z b g
  refine ⟨a,hr.core,core_blocks p he hr,balanced_iso ?_ (cost_eq hl)⟩
  intro i j hm
  change (g.val * hr.core.inv) i j ≠ 0 at hm
  rw [keep_column p he hr hg] at hm
  exact (hs (p j)).mul (show Down a b L.val from hl.1) i j hm


end Controlled
end Holant.Channel.Filtration